"""Scout: Fable keeps looking online for new problems and better methods (Josh 11/29: "keep working with fable to find
something keep looking online for better ways or ideas to integrate if needed otherwise just keep infenecing").

    py -3.12 scripts/scout.py [--force]

Runs at most every 6 hours, only when `pace.py --lean` allows Claude and a Claude lease is free. Fable 5.2 reads the
table, lessons, history and recent round logs, searches the web, and:
  1. proposes new open TCS / AI-theory problems (each checked open with two sources) as JSON rows that this script
     appends to TABLE.md as `queued`, skipping duplicates;
  2. writes work/briefs/scout-<date>.md: what is new in AI-for-math / automated research worth adopting;
  3. may make one small improvement to scripts/ (prompts, phase logic), only if `py -3.12 -m pyflakes scripts`,
     `py -3.12 scripts/selftest.py` and `py -3.12 scripts/round.py --dry --claude no` pass, then commits it.
"""
import datetime as dt
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import models  # noqa: E402
import round as rnd  # noqa: E402

STAMP = rnd.STATE / "scout-last.json"
EVERY_H = 24  # rounds come first for Fable; their own open and novelty checks already search online


def due():
    try:
        return time.time() - json.loads(STAMP.read_text(encoding="utf-8"))["t"] > EVERY_H * 3600
    except (OSError, ValueError, KeyError):
        return True


def prompt(focus=""):
    t = rnd.read_table()
    names = "\n".join(f"- {r['problem']} [{r['status']}]" for r in t["rows"])
    recent = sorted((rnd.STATE / "rounds").glob("*"))[-6:] if (rnd.STATE / "rounds").exists() else []
    logs = "\n".join(f"### {d.name}\n" + (d / "round.log").read_text(encoding="utf-8")[-1500:]
                     for d in recent if (d / "round.log").exists())
    hist = (rnd.REPO / "HISTORY.md").read_text(encoding="utf-8")[:3000]
    lessons = rnd.LESSONS.read_text(encoding="utf-8")[-3000:] if rnd.LESSONS.exists() else ""
    today = dt.date.today().isoformat()
    return f"""You are the scout for this repo (public: github.com/JoshWright22/tcs-conjectures; current directory). You lead
the research (Josh: "fable should be running the research"). The repo publishes only NOVEL, IMPORTANT results we can prove (a fresh judge scores each 1-10 and only 7+ is published), on open
problems in theoretical computer science and AI/ML theory, attacked by several models that check each other, verified
in Lean 4 where possible. Earlier research: work/briefs/research-fable.md (read it if present).

Problems already in TABLE.md (don't repeat these):
{names}

Recent round logs:
{logs}

HISTORY.md (start):
{hist}

LESSONS.md (end):
{lessons}

UNCROWDED ONLY (Josh 11/29: "the whole point is to tackle problems in spaces no one has bothered"). Many AI efforts
now swarm google-deepmind/formal-conjectures and erdosproblems.com (open-math-agents, SolveEveryProblem,
conjectures-lean, The-Last-Math-Competition, solved-conjectures, ProveIt, V3R1T4S and more). Before proposing a problem,
search GitHub (code, PRs, issues) and the web for AI or Lean work on it in the last 90 days; drop it if anyone is on
it. Problems already stated in formal-conjectures are almost always crowded: prefer problems with no Lean statement.
Every row you return is checked again by scripts/crowd.py and dropped if crowded, so don't waste effort on those.
crowd.py searches GitHub for the first words of the row name (up to the first ":", "?" or "("), so start each name
with the problem's distinctive technical term ("Tape merge optimality ...", not "Merging two sorted lists ...", which
matches every LeetCode repo and gets a good row dropped). Test a row before returning it:
`py -3.12 -c "import sys; sys.path.insert(0,'scripts'); import crowd; print(crowd.summary(crowd.check({{'problem': '<name>', 'source': '<source>', 'open check': '', 'notes': '', 'Lean statement': 'ours'}})))"`.
crowd.py only sees the name you give the row, so also search repositories yourself under every name the literature
uses (11/30: a row named "One-third two-thirds conjecture" passed while two Lean repos sat under "1/3-2/3 conjecture"):
`gh search repos "<name as papers write it>" --updated ">=<date 90 days ago>" --json fullName,description`.
To open a source yourself when no fetch tool is available: `curl -s "https://export.arxiv.org/api/query?id_list=<id>"`
returns the abstract, and `https://en.wikipedia.org/w/index.php?title=<Page>&action=raw` returns page text.
{("FOCUS FOR THIS RUN: " + focus + chr(10)) if focus else ""}
TASKS (use web search and fetch heavily; open real sources):
1. Find 5-10 NEW open problems in TCS / AI theory that are RENOWNED but that no AI or Lean effort is working on
   (Josh 11/30: "we want our lean to work on popular renown projects that arent being workedd on not just working on
   small things"). Renowned means a named conjecture or open problem that researchers know: stated in a survey,
   textbook, Wikipedia's lists of unsolved problems in computer science, a famous open-problem list (COLT open problems,
   Open Problem Garden, Aaronson / Lipton-Regan / Kalai blog problems, Simons or Dagstuhl workshop lists), or a paper
   cited 50+ times. Skip one-paper curiosities and small tabulated values nobody cites. Uncrowded still applies: drop it
   if another AI or Lean effort has touched it in the last 90 days. For each, the goal is a result a researcher in that
   field would cite: a general theorem, a better asymptotic bound or constant on a named problem, a counterexample to a
   named conjecture, or a new case of a renowned conjecture. IMPORTANT RESULTS ONLY (Josh 11/30: "im only looking for
   important results"): never propose a row whose best outcome is a small-case table, exact values for small n, or a
   computer enumeration; small cases count only as evidence toward the general statement, so name the row and its
   notes after the general target. Check each is still open with two sources (the paper and a citation search).
2. Look for what's new in AI-for-math and automated research (provers, search methods, verification tricks) that our
   loop (scripts/round.py) should adopt; write findings and a ranked list of changes to work/briefs/scout-{today}.md.
3. Optionally make ONE small, clearly beneficial change under scripts/ (a better prompt, a missing check). Only commit
   it if `py -3.12 -m pyflakes scripts`, `py -3.12 scripts/selftest.py` and `py -3.12 scripts/round.py --dry --claude no`
   all pass: `git add scripts` then `git commit -m "Scout: <what>"` then `git push origin HEAD`. Never edit TABLE.md,
   results/ or LeanConjectures/ yourself, never post anywhere, email anyone, or open PRs/issues.

End your reply with one JSON object:
{{"rows": [{{"problem": "<short name: what is asked>", "source": "<paper + URL>", "field": "...",
  "Lean statement": "<FC `path.lean` or ours>", "chance": "Low|Med|High: <one-line reason>",
  "open check": "<two URLs>", "notes": "<the general result we would aim for; small cases only as evidence>",
  "renown": "High|Med|Low: <why researchers know it: named conjecture, survey, citations>"}}],
 "changed_scripts": "<commit sha or empty>", "summary": "<3 lines>"}}"""


def add_rows(rows):
    import crowd
    kept = []
    for x in rows:
        row = {"problem": x.get("problem", ""), "source": x.get("source", ""), "open check": x.get("open check", ""),
               "notes": x.get("notes", ""), "Lean statement": x.get("Lean statement", "ours")}
        c = crowd.check(row)
        print(("CROWDED, dropped: " if c["crowded"] else "clear: ") + row["problem"][:70] + " :: " + crowd.summary(c))
        if c["crowded"]:
            continue
        if str(x.get("renown", "")).lower().startswith("low"):
            print("not renowned, dropped: " + row["problem"][:70])  # Josh 11/30: renowned problems, not small things
            continue
        kept.append(x)
    rows = kept
    with rnd.Lock():
        t = rnd.read_table()
        have = {r["problem"].lower()[:40] for r in t["rows"]}
        if "open check" not in t["cols"]:
            t["cols"].insert(t["cols"].index("notes"), "open check")
        added = 0
        for x in rows:
            name = rnd.clean(x.get("problem", ""))
            if not name or name.lower()[:40] in have:
                continue
            row = {c: "" for c in t["cols"]}
            row.update({k: rnd.clean(v) for k, v in x.items() if k in t["cols"]})
            row.update({"problem": name, "status": "queued", "rank": "999", "models tried": ""})
            if x.get("renown"):
                row["notes"] = rnd.clean(f"renown: {x['renown']}. {row.get('notes', '')}")
            t["rows"].append(row)
            have.add(name.lower()[:40])
            added += 1
        rnd.write_table(t)
    return added


def main(force=False, focus=""):
    if not force and not due():
        print("scout: not due")
        return
    if not rnd.claude_allowed("auto"):
        print("scout: pace gives no Claude now")
        return
    lease = rnd.claim_lease("tcs-conjectures scout")
    if not lease:
        print("scout: no free Claude slot")
        return
    try:
        STAMP.parent.mkdir(parents=True, exist_ok=True)
        STAMP.write_text(json.dumps({"t": time.time()}), encoding="utf-8")
        r = models.call("claude", prompt(focus), "scout", timeout_min=120, max_turns=200, git=True)
        out = rnd.STATE / f"scout-{dt.datetime.now():%Y%m%d-%H%M}.md"
        out.write_text(r.text, encoding="utf-8")
        j = models.extract_json(r.text) or {}
        n = add_rows(j.get("rows") or [])
        if n:
            with rnd.Lock():
                rnd.add_history(f"- {dt.date.today().isoformat()} Scout (Claude Fable 5.2) added {n} problems to TABLE.md")
                R = type("R", (), {"slug": "scout", "lean_path": rnd.REPO / "x", "push": True, "log": staticmethod(print)})()
                rnd.commit(R, f"Scout: {n} new candidate problems")
        print(json.dumps({"ok": r.ok, "added": n, "summary": j.get("summary", ""), "changed": j.get("changed_scripts", "")}))
        if n:  # new problems: re-rank the whole queue by AI breakthrough odds x value (Josh 11/30)
            import rank
            rank.rank()
    finally:
        rnd.release_lease(lease)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    main("--force" in a, a[a.index("--focus") + 1] if "--focus" in a else "")
