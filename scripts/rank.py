"""Rank every waiting problem by how worth it is to throw compute at it.

Josh 11/30: "lean dispatcher needs to better rank problems that are worth throwing compute at basiclly needs to rank all
the problems it found based on how likely it thinks ai will make a breakthrough".

One Fable session reads every queued / retryable row and scores each:
  p     = chance (0-1) that our loop (frontier models + exhaustive/SAT search + Lean, a few hours to days of compute)
          produces a result a researcher in the field would cite
  value = 1-10, importance to researchers of the best realistic outcome (Josh 11/30: "im only looking for important
          results"); a small-case table or exact small values is 1-2
Rows with value below MIN_VALUE become `skip (minor)` (no compute goes to them); a row whose notes aim only at small
cases gets the general target the ranker names. The rest are ordered by p * value; the order goes into TABLE.md's
`rank` column, which round.pick() follows.

    py -3.12 scripts/rank.py            rank now
"""
import datetime as dt
import json
import sys

import models
import round as rnd

MIN_VALUE = 5  # Josh 11/30: rows below this importance get no compute
FIELDS = ("problem", "source", "field", "chance", "open check", "notes", "status", "models tried")


def waiting(t):
    return [r for r in t["rows"] if r["status"].startswith("queued") or r["status"].startswith("deep")
            or (r["status"].startswith("failed") and rnd.tries(r) < 2)]


def prompt(rows):
    listing = "\n".join(f"{i}. " + json.dumps({k: r.get(k, "")[:400] for k in FIELDS}, ensure_ascii=False)
                        for i, r in enumerate(rows))
    return f"""You decide where this repo spends its compute. It is an automated research loop on open problems in
theoretical computer science: frontier AI models sketch ideas and run exhaustive / SAT / ILP searches, and a proof is
then written and checked in Lean 4. A round gets a few hours; a deep campaign gets up to about a day of compute.

Score EVERY problem below (Josh: "rank all the problems it found based on how likely it thinks ai will make a
breakthrough"):
- p: your honest probability (0 to 1) that this loop produces a result a researcher in the field would cite: a
  counterexample, a new case of the famous statement, a better bound or constant, a new exact value people care about.
  High p needs a concrete AI-friendly route: a finite search that could find a witness, a small case within reach of
  SAT/exhaustive search, a known proof technique that might push one step further. Famous problems that resisted
  experts for decades with no computational angle get a low p.
- value: 1-10, IMPORTANCE TO RESEARCHERS of the best realistic outcome (Josh 11/30: "im only looking for important
  results"). 8-10: settles or substantially advances a renowned problem. 6-7: a general theorem, a better asymptotic
  bound or constant on a named problem, a counterexample to a named conjecture, a new case of a renowned conjecture that
  papers would cite. 3-5: a modest special case or an incremental bound few would cite. 1-2: the best realistic outcome
  is a small-case table, exact values for small n, a computer enumeration, a special case nobody cites, or re-proving a
  known result. Rows below {MIN_VALUE} get no compute at all, so score honestly.
- route: one line, the concrete attack you would fund, aimed at the GENERAL statement. Small cases are evidence only.
- general_target: if the row's notes or route aim only at small cases / exact small values but a general version exists
  (a bound for all n, the asymptotic constant, the named conjecture itself), name that general statement in one line
  and score value and p for IT; else empty.
Use what you know; you may do a quick check if one fact decides a score, but do not research at length.

Problems:
{listing}

End with one JSON object: {{"scores": [{{"i": <number>, "p": 0.0, "value": 0, "route": "...", "general_target": ""}},
...]}} covering every
number above."""


def rank(log=print):
    with rnd.Lock():
        t = rnd.read_table()
        rows = waiting(t)
    if not rows:
        log("rank: nothing waiting")
        return 0
    r = models.call("claude", prompt(rows), "rank problems", timeout_min=30, max_turns=30, log=log)
    j = models.extract_json(r.text) if r.ok else None
    scores = {}
    for s in (j or {}).get("scores", []):
        try:
            i = int(s["i"])
            scores[rows[i]["problem"]] = (float(s["p"]) * float(s["value"]), float(s["p"]), float(s["value"]),
                                          str(s.get("route", ""))[:200], str(s.get("general_target") or "")[:300])
        except (KeyError, ValueError, TypeError, IndexError):
            continue
    if not scores:
        log("rank: no usable scores; order unchanged")
        return 0
    today = dt.date.today().isoformat()
    with rnd.Lock():
        t = rnd.read_table()
        minor = 0
        for row in t["rows"]:
            if row["problem"] in scores and scores[row["problem"]][2] < MIN_VALUE and row in waiting(t):
                ev, p, v, route, gen = scores[row["problem"]]
                row["status"] = "skip (minor)"
                row["chance"] = rnd.clean(f"AI odds {p:.2f}, value {v:.0f}/10 ({today}): below {MIN_VALUE}, no compute")
                minor += 1
        ordered = sorted((r for r in t["rows"] if r["problem"] in scores and r in waiting(t)),
                         key=lambda r: -scores[r["problem"]][0])
        for n, row in enumerate(ordered, 1):
            ev, p, v, route, gen = scores[row["problem"]]
            row["rank"] = str(n)
            row["chance"] = rnd.clean(f"AI odds {p:.2f}, value {v:.0f}/10 ({today}): {route}")
            if gen and "GENERAL TARGET" not in row["notes"] and not row["status"].startswith("deep"):
                row["notes"] = rnd.clean(f"GENERAL TARGET: {gen}. Small cases are evidence only. {row['notes']}")[:600]
        for row in t["rows"]:  # anything waiting the ranker skipped goes after the ranked ones
            if row in waiting(t) and row["problem"] not in scores:
                row["rank"] = "900"
        rnd.write_table(t)
        R = type("R", (), {"slug": "rank", "lean_path": rnd.REPO / "x", "push": True, "log": staticmethod(log)})()
        rnd.commit(R, f"Rank {len(ordered)} waiting problems by AI breakthrough odds x importance; {minor} skipped as minor")
    for row in ordered[:10]:
        log(f"{row['rank']:>3}  {scores[row['problem']][1]:.2f} x {scores[row['problem']][2]:.0f}  {row['problem'][:80]}")
    return len(ordered)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    rank()
