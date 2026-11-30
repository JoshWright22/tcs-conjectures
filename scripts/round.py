"""One round of the crosscheck loop: one problem from the top of TABLE.md, worked by every model available.

    py -3.12 scripts/round.py [--claude auto|yes|no] [--rank N] [--no-push] [--dry]

Phases (each model call is logged to %LOCALAPPDATA%\\crosscheck\\rounds\\<stamp>-<slug>\\):
  0 open check    one model with web search confirms the problem is still open, with 2 sources whose links we fetch
  A sketches      every available model independently writes a proof sketch, special case or counterexample search
  B crosscheck    every available model critiques all sketches and votes; the best plan wins
  C formalize     the lead model (Claude when the pace allows it, else GPT, else Gemini) writes the Lean file and
                  iterates on compiler errors; a second model gets one more try with the first one's notes
  D verify        scripts/verify.py: lake build, no sorry, standard axioms, kernel match with formal-conjectures
  E faithfulness  a model that did not write the proof checks the statement says what the README will claim
  F novelty       re-check that nobody solved it already
Then results/<slug>/, TABLE.md, README.md, HISTORY.md, docs/ (the site) are updated, committed and pushed.
A failed round records what was tried and re-ranks the row. Claude use follows `pace.py --lean`.
"""
import concurrent.futures as cf
import datetime as dt
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import models  # noqa: E402
import verify as verifier  # noqa: E402
import site_gen  # noqa: E402

REPO = models.REPO
FC = REPO / "ref" / "formal-conjectures"
TABLE = REPO / "TABLE.md"
LESSONS = REPO / "LESSONS.md"
PACE = Path("C:/Users/awsom/Projects/Claude-General/_Tools/usage/pace.py")
STATE = Path(os.environ.get("LOCALAPPDATA", str(Path.home()))) / "crosscheck"
CHANCE = {"High": 0, "Med": 1, "Low-Med": 2, "Low": 3}
DONE = ("verified", "partial", "counterexample", "skip", "parked")

RULES = (
    "House rules: this is a public repo of notable, honestly labelled advances on open problems that we can prove, checked in "
    "Lean 4 + Mathlib (Lean v4.33.1, Mathlib v4.33.1, formal-conjectures pinned at d0fda09 under ref/ and as a lake "
    "dependency). Aim for the most notable result you can actually prove; a fully verified result beats an unverified claim. Never claim more "
    "than Lean checks. Never post anything anywhere, never email anyone, never open PRs or issues. Don't touch "
    "files outside this repo. Long computations are welcome (this whole round runs under the shared-machine scheduler); "
    "use at most 8 CPU cores and 8 GB RAM at once. Only stop processes you started yourself, by their PID; never "
    "taskkill by image name (11/29 a worker killed every python.exe on the PC, including two other rounds). "
    "Aim for NOVEL BREAKTHROUGHS (Josh 11/29: \"you should be trying to make novel breakthroughs\"): a result a "
    "researcher in the field would cite. Aim to PROVE something new (a theorem, "
    "a new case, a new exact value, a better bound); refuting someone else's claimed proof is not our result (Josh "
    "11/29: \"I'd prefer to actually prove something\"). Read the DOSSIER first: if any item in it already proves "
    "your claim (an AI journal like Ideosphere, a Zenodo note, an SSRN copy, a GitHub Lean repo), pick a different "
    "claim or say nothing new is in reach. "
    "IMPORTANT RESULTS ONLY (Josh 11/30: \"im only looking for important results\"): the target is the GENERAL "
    "statement: a theorem for all n, a better asymptotic bound or constant on a named problem, a counterexample to a "
    "named conjecture, or a new case of a renowned conjecture that researchers would cite. Exact values for small n, "
    "tables a computer can enumerate, and special cases nobody cites are evidence or a stepping stone toward the "
    "general statement, never the result. Before publishing, a fresh judge that sees only the problem and a one-line "
    "description scores the result 1-10 for importance; below 7 it is filed under results/minor/ and not published."
)
IMPORTANT_MIN = 7  # importance score (1-10) a result needs to be published (Josh 11/30)
MINOR_DIR = REPO / "results" / "minor"  # stepping stones: kept and verifiable, never in README Results or counts


# ---------- TABLE.md ----------

def read_table():
    text = TABLE.read_text(encoding="utf-8")
    head, rest = text.split("<!-- TABLE START", 1)
    marker_line, rest = rest.split("\n", 1)
    body, tail = rest.split("<!-- TABLE END -->", 1)
    lines = [l for l in body.strip().splitlines() if l.strip()]
    header, rows = lines[0], lines[2:]  # lines[1] is the |---| separator
    cols = [c.strip() for c in header.strip("|").split("|")]
    parsed = []
    for r in rows:
        cells = [c.strip() for c in r.strip()[1:-1].split("|")]  # cells never hold "|" (clean() replaces it)
        cells += [""] * (len(cols) - len(cells))
        parsed.append(dict(zip(cols, cells)))
    return {"head": head, "marker": "<!-- TABLE START" + marker_line, "cols": cols, "rows": parsed, "tail": tail}


def write_table(t):
    def level(r):
        return CHANCE.get(r["chance"].split(":")[0].strip(), 3)

    def group(r):
        s = r["status"]
        if s.startswith(("verified", "partial", "counterexample")):
            return 0
        if s.startswith(("deep", "queued", "working")):
            return 1
        if s.startswith("failed"):
            return 2
        return 3
    t["rows"].sort(key=lambda r: (group(r), level(r) if group(r) in (1, 2) else 0, tries(r), int(r["rank"] or 999)))
    for i, r in enumerate(t["rows"], 1):
        r["rank"] = str(i)
    out = [t["head"].rstrip("\n") + "\n\n" + t["marker"],
           "| " + " | ".join(t["cols"]) + " |",
           "| " + " | ".join("---:" if c == "rank" else ":---" for c in t["cols"]) + " |"]
    for r in t["rows"]:
        out.append("| " + " | ".join(clean(r.get(c, "")) for c in t["cols"]) + " |")
    TABLE.write_text("\n".join(out) + "\n<!-- TABLE END -->" + t["tail"], encoding="utf-8")


def clean(s):
    return " ".join(str(s).replace("|", "/").split())


def tries(r):
    m = re.search(r"failed \((\d+)", r["status"])
    return int(m.group(1)) if m else 0


def campaigns(r):
    m = re.search(r"deep \((\d+)", r["status"])
    return int(m.group(1)) if m else 0


def pick(t, rank=None):
    if rank is not None:
        return next((r for r in t["rows"] if r["rank"] == str(rank)), None)
    ready = [r for r in t["rows"]
             if (r["status"].startswith("deep") and campaigns(r) < 3) or r["status"].startswith("queued")
             or (r["status"].startswith("failed") and tries(r) < 2)]
    # Josh 11/30: "rank all the problems it found based on how likely it thinks ai will make a breakthrough":
    # scripts/rank.py writes the order (AI breakthrough odds x value) into the rank column; lowest rank runs first.
    # Ties / unranked rows: renown High, then Med (Josh 11/30: "popular renown projects"), then deep campaigns.
    order = {"high": 0, "med": 1}

    def key(r):
        try:
            n = int(r.get("rank") or 999)
        except ValueError:
            n = 999
        ren = (re.search(r"renown:\s*(\w+)", r.get("notes", ""), re.I) or [None, ""])[1].lower()
        return (n, order.get(ren, 2), not r["status"].startswith("deep"))
    ready.sort(key=key)
    return ready[0] if ready else None


def slug_of(row):
    name = row["problem"].split(":")[0]
    s = re.sub(r"[^a-z0-9]+", "-", name.lower().replace("ö", "o").replace("é", "e")).strip("-")
    return s[:50].strip("-")


def module_of(slug):
    return "".join(w.capitalize() for w in slug.split("-"))


def fc_file(row):
    if not row["Lean statement"].strip().startswith("FC"):
        return None  # "ours (reuse FC ... helpers)" is not an FC statement
    m = re.search(r"`([^`]+\.lean)`", row["Lean statement"])
    return FC / "FormalConjectures" / m.group(1) if m else None


def fc_module(path):
    rel = path.relative_to(FC).with_suffix("")
    return ".".join(p if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", p) else f"«{p}»" for p in rel.parts)


# ---------- helpers ----------

class Round:
    def __init__(self, row, claude_ok, push=True):
        self.row, self.claude_ok, self.push = row, claude_ok, push
        self.slug = slug_of(row)
        self.module = module_of(self.slug)
        self.lean_path = REPO / "LeanConjectures" / f"{self.module}.lean"
        self.stamp = dt.datetime.now().strftime("%Y%m%d-%H%M")
        self.dir = STATE / "rounds" / f"{self.stamp}-{self.slug}"
        self.dir.mkdir(parents=True, exist_ok=True)
        self.work = REPO / "work" / self.slug  # gitignored scratch the models share
        self.work.mkdir(parents=True, exist_ok=True)
        self.fc = fc_file(row)
        self.fc_text = self.fc.read_text(encoding="utf-8") if self.fc and self.fc.exists() else ""
        self.fc_mod = fc_module(self.fc) if self.fc and self.fc.exists() else None
        self.panel = [m for m in ("claude", "gemini", "gpt") if (m != "claude" or claude_ok) and models.available(m)]
        self.did = {}  # model -> list of roles
        self.notes = []

    def log(self, msg):
        line = f"{dt.datetime.now():%H:%M:%S} {msg}"
        print(line, flush=True)
        with open(self.dir / "round.log", "a", encoding="utf-8") as f:
            f.write(line + "\n")

    def ask(self, model, role, prompt, **kw):
        r = models.call(model, prompt, f"{self.slug} {role}", log=lambda m: self.log(f"[{role}] {m}"), **kw)
        (self.dir / f"{role}-{model}.md").write_text(prompt + "\n\n=== REPLY ===\n\n" + r.text, encoding="utf-8")
        if r.ok:
            self.did.setdefault(model, []).append(role)
        return r

    def parallel(self, role, prompts, **kw):
        with cf.ThreadPoolExecutor(len(prompts)) as ex:
            futs = {m: ex.submit(self.ask, m, role, p, **kw) for m, p in prompts.items()}
            return {m: f.result() for m, f in futs.items()}

    def context(self):
        lessons = LESSONS.read_text(encoding="utf-8")[-6000:] if LESSONS.exists() else ""
        if self.fc_text:
            stmt = (f"The formal-conjectures Lean file ({self.fc.relative_to(REPO).as_posix()}), importable as "
                    f"`import {self.fc_mod}`:\n```lean\n{self.fc_text}\n```\n")
        else:
            stmt = ("There is no Lean statement of this problem yet. Read the source paper (link above) for the exact "
                    "statement; whoever formalizes must write a faithful Lean statement themselves.\n")
        return (f"PROBLEM: {self.row['problem']}\nSOURCE: {self.row['source']}\nFIELD: {self.row['field']}\n"
                f"TABLE NOTES: {self.row['notes']}\nOPEN CHECK NOTES: {self.row.get('open check', '')}\n"
                f"EARLIER ATTEMPTS: {self.row['models tried']}\n\n{stmt}\n"
                f"DOSSIER (collected automatically from arXiv, OpenAlex, DataCite, Ideosphere and GitHub; "
                f"{self.work.relative_to(REPO).as_posix()}/dossier.md):\n{getattr(self, 'dossier', '')[:9000]}\n\n"
                f"Lessons from earlier rounds (LESSONS.md):\n{lessons}\n\n{RULES}\n")

    def lead(self):
        """Fable leads whenever the pace allows it, else Gemini, else GPT (Josh 11/29)."""
        return self.panel[0] if self.panel else None

    def checker(self):
        """Gemini checks the lead (else GPT); never the lead itself."""
        for m in ("gemini", "gpt"):
            if m in self.panel and m != self.lead() and models.available(m):
                return m
        return None

    def first_ok(self, order, role, prompt, **kw):
        for m in order:
            if m in self.panel:
                r = self.ask(m, role, prompt, **kw)
                if r.ok:
                    return r
        return None


class Lock:
    """Cross-process lock for TABLE.md edits, git commits and pre-builds (two rounds may run at once)."""

    def __init__(self, name="repo", stale_s=1800):
        self.path = STATE / f"{name}.lock"
        self.stale_s = stale_s

    def __enter__(self):
        import time
        STATE.mkdir(parents=True, exist_ok=True)
        while True:
            try:
                fd = os.open(self.path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
                os.write(fd, str(os.getpid()).encode())
                os.close(fd)
                return self
            except FileExistsError:
                try:
                    if time.time() - self.path.stat().st_mtime > self.stale_s:
                        self.path.unlink()
                        continue
                except OSError:
                    pass
                time.sleep(2)

    def __exit__(self, *exc):
        try:
            self.path.unlink()
        except OSError:
            pass


def claim_lease(who):
    """One Claude slot in Josh's shared pace leases for the length of a round; None when none is free."""
    try:
        p = subprocess.run(["py", "-3.12", str(PACE), "--lean-claim", who, "12600"],
                           capture_output=True, text=True, timeout=60)
        m = re.search(r"claimed lease:(\w+)", p.stdout)
        return m.group(1) if m else None
    except Exception:
        return None


def release_lease(lid):
    if lid:
        subprocess.run(["py", "-3.12", str(PACE), "--release", lid], capture_output=True, text=True, timeout=60)


def link_alive(url):
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "crosscheck-bot/0.1"}, method="GET")
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.status < 400
    except Exception:
        return False


def git(*args):
    return subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True, encoding="utf-8", errors="replace")


# ---------- phases ----------

VENUES = ("Check every venue: Google Scholar and Semantic Scholar 'cited by' of the source paper; arXiv full-text search "
          "(math.CO, math.NT, cs.CC, cs.DS, cs.DM, cs.LG, cs.GT, cs.IT, cs.FL) under every name of the problem and its "
          "authors; DBLP for the authors' later papers; ECCC; erdosproblems.com and OEIS when relevant; MathOverflow and "
          "TCS Stack Exchange; Open Problem Garden; the formal-conjectures repo history (a problem may have been retagged "
          "solved) AND its open/merged pull requests; Mathlib. Also the venues where most earlier AI-era resolutions "
          "were found (Fable research 11/29, from solved-conjectures' 24 withdrawals): Zenodo and figshare via "
          "DataCite search (api.datacite.org/dois?query=...), the Omega Institute tracker, Principia Math, personal "
          "GitHub Lean repos (GitHub code search for the problem's name), and the solved-conjectures repo itself "
          "(github.com/1337isnot1337/solved-conjectures, both main and research branches). Look for equivalent "
          "formulations and direct consequences of known theorems too.")


def phase_open(R):
    prompt = (R.context() + "\nTASK (open check, no proving): Search the web (arXiv, erdosproblems.com, OEIS, MathOverflow, "
              "the source paper, Google Scholar) and decide whether this problem, exactly as stated in the Lean file, is "
              "still OPEN as of today, or has been solved / disproved. " + VENUES + " Give at least two independent sources with "
              "real URLs that you actually opened. End your reply with one JSON object: "
              '{"open": true|false, "solved_by": "<who/where or empty>", "sources": ["url1", "url2"], '
              '"partial_known": "<known special cases, one line>", "note": "<one line>"}')
    # kept short so the round's time goes to attempts (Josh 11/30); the novelty re-check runs again only on a result
    r = R.first_ok(["claude", "gpt", "gemini"], "open", prompt, timeout_min=10, max_turns=15)
    j = models.extract_json(r.text) if r else None
    if not j:
        R.log("open check: no usable answer; the round stops and the row goes back to the queue")
        return {"open": None, "sources": [], "note": "open check failed", "partial_known": ""}
    j["sources"] = [u for u in j.get("sources", []) if isinstance(u, str) and link_alive(u)]
    R.log(f"open check: open={j.get('open')} live sources={len(j['sources'])} {j.get('note', '')}")
    return j


def phase_sketch(R, openinfo):
    task = ("\nTASK (sketch, independent work): Find the most notable result you can actually prove and get "
            "verified in Lean here: a full proof, a counterexample, or a clearly stated special case / partial result "
            f"(known special cases: {openinfo.get('partial_known', '')}). You may run quick Python searches in "
            f"{R.work.relative_to(REPO)}/ (create it; first runs under ~15 CPU-minutes, the deep campaign below can run for hours). Write your sketch to "
            f"{R.work.relative_to(REPO)}/sketch-<yourname>.md with: (1) the exact claim, (2) kind: full | counterexample | "
            "partial, (3) the proof or the witness, step by step, (4) the Mathlib facts the Lean proof will need, "
            "(5) your honest confidence it formalizes in under 2 hours, (6) frontier: the best previously known result, "
            "taken from the dossier and open-check notes above. "
            "SPEND YOUR TIME ON ATTEMPTS, NOT RESEARCH (Josh 11/30: \"it needs to spend time trying to find lean solutions "
            "not cross checking refrences and research all the time instead trying novel ideas\"): the literature check is "
            "already done, so do not search the web or re-read papers beyond a quick look at the source statement. Try at "
            "least three genuinely different ideas of your own (a new construction, an exhaustive / SAT / ILP search that "
            "finds a witness or shows the pattern a general proof must follow, a new lemma or reduction, a different "
            "induction), and start a Lean "
            f"skeleton in {R.work.relative_to(REPO)}/ early, with the core lemma left as `sorry`, compiling it with "
            "`lake env lean`, so the claim is shaped by what Lean can check. Falsify first: before you propose a claim, test it by exact or "
            "exhaustive computation on every case small enough to run, and say in the sketch what you ran and what "
            "it showed. AIM AT THE GENERAL STATEMENT (Josh 11/30: \"im only looking for important results\"): a "
            "theorem for all n, a better general bound or constant, a counterexample to a named conjecture, or a new "
            "case of a renowned conjecture researchers would cite. Exact values for small n and computer-enumerable "
            "tables are evidence and stepping stones (use them to guess the pattern, then prove the pattern), never the "
            "claim; a judge scores importance before publishing and anything below 7/10 is not published. Work in "
            "tiers: write down the full result first, then one or two weaker GENERAL results that would still be cited "
            "(a weaker bound for all n, a natural infinite subclass), try the strongest first and claim the highest "
            "tier you actually proved. "
            "Then end your reply with one JSON object: "
            '{"claim": "...", "kind": "full|counterexample|partial", "confidence": "Low|Med|High", '
            '"frontier": "<previous best and its URL>", "summary": "<3 lines>", '
            '"deep_target": "<if nothing is provable now: the single most important open target you found with a concrete '
            'computational or proof route (e.g. a witness that would beat the record bound, or the general lemma the '
            'small cases point to; never just more small cases), else empty>", '
            '"deep_route": "<the route: what to run or prove, why it could work, rough CPU-hours>"}\n'
            "Never answer just 'nothing notable is in reach': if no claim is provable now, name the best deep target.")
    lead = R.lead()

    def more(text):
        j = models.extract_json(text) or {}
        if (j.get("claim") and "no claim" not in str(j.get("claim")).lower()) or j.get("deep_target"):
            return None
        return ("You stopped before reaching a claim or a deep target. Don't conclude yet: run the concrete attempts you "
                "listed (bigger searches, the other constructions, the proof route you judged unlikely), at least two "
                "more, then end with the same JSON. If a provable claim is still out of reach, the JSON must name the "
                "single most notable open target you found as deep_target, with deep_route.")
    return {lead: R.ask(lead, "sketch", R.context() + task.replace("<yourname>", lead), timeout_min=60, max_turns=120,
                        keep_going=more, nudges=2)}


def phase_crosscheck(R, sketches):
    good = {m: r.text for m, r in sketches.items() if r.ok}
    if not good:
        return None, {}
    if len(good) == 1:
        # one lead sketch: the checker (Gemini, else GPT) critiques it; the lead then formalizes with the critique
        m = next(iter(good))
        checker = R.checker()
        if not checker:
            return m, {}
        task = ("\nTASK (check the lead's plan): Below is a sketch by another model. Find gaps, false steps, overclaims, "
                "wrong readings of the statement, and any sign the result is already known. Check small cases yourself "
                "if useful. Be concrete: quote the first false step. End with one JSON object: "
                '{"verdict": "sound|fixable|fatal", "fatal_flaw": "<quote or empty>", '
                '"plan": "<the concrete plan for the Lean proof, fixing the gaps you found>"}\n\n### Sketch\n'
                + good[m][-8000:])
        r = R.ask(checker, "check", R.context() + task, timeout_min=12, max_turns=20)
        j = (models.extract_json(r.text) if r.ok else None) or {}
        R.log(f"check by {checker}: {j.get('verdict', 'no answer')} {str(j.get('fatal_flaw', ''))[:120]}")
        if j.get("verdict") == "fatal":
            R.notes.append(f"plan rejected by {checker}: {str(j.get('fatal_flaw', ''))[:200]}")
            return None, {}
        return m, ({checker: f"{j.get('plan', '')} (flaws to fix: {j.get('fatal_flaw', '')})"} if j else {})
    listing = "\n\n".join(f"### Sketch by {m}\n{t[-7000:]}" for m, t in good.items())
    task = ("\nTASK (crosscheck): Below are independent sketches by different models. Critique each one: find gaps, "
            "false steps, overclaims and wrong readings of the Lean statement; check small cases yourself if useful. "
            "Then pick the single plan most likely to give a correct, Lean-verified, notable result (you may pick your "
            "own only if it is truly best). End with one JSON object: "
            '{"best": "<model name>", "scores": {"<model>": 0-10, ...}, "fatal_flaws": {"<model>": "..."}, '
            '"plan": "<the concrete plan for the Lean proof, fixing the gaps you found>"}\n\n' + listing)
    votes = R.parallel("crosscheck", {m: R.context() + task for m in R.panel}, timeout_min=25, max_turns=30)
    score, plans = {m: 0.0 for m in good}, {}
    for voter, r in votes.items():
        j = models.extract_json(r.text) if r.ok else None
        if not j:
            continue
        for m, s in (j.get("scores") or {}).items():
            if m in score:
                try:
                    score[m] += float(s) * (0.5 if m == voter else 1.0)  # self-votes count half
                except (TypeError, ValueError):
                    pass
        plans[voter] = j.get("plan", "")
        if j.get("best") in score and j.get("best") != voter:  # no bonus for picking your own sketch
            score[j["best"]] += 6 if voter == "claude" else 3  # Fable leads the research: its pick counts double
    best = max(score, key=score.get)
    R.log(f"crosscheck scores: {score} -> {best}")
    return best, plans


def phase_formalize(R, best, sketches, plans, lead_order):
    sketch = sketches[best].text[-8000:] if best else ""
    plan_txt = "\n".join(f"- plan from {m}: {p}" for m, p in plans.items() if p)[-6000:]
    rel = R.lean_path.relative_to(REPO).as_posix()
    base = (R.context() + f"\nTASK (formalize): Write {rel} (module LeanConjectures.{R.module}) proving the result "
            f"below, and iterate until it compiles. Compile with: `lake build LeanConjectures.{R.module}` "
            f"(or `lake env lean {rel}` for a quick check once the imports are built). Rules:\n"
            + (f"- `import {R.fc_mod}` and reuse its definitions; open its namespace as needed.\n"
               "- Put `-- CLAIM: full <fully.qualified.fc.theorem>` right above a theorem whose statement is exactly the "
               "formal-conjectures statement (copy it verbatim), or `-- CLAIM: negation <fc.theorem>` above a theorem "
               "stating `¬ (<the same statement>)`, or `-- CLAIM: partial` above a special case / weaker result.\n"
               if R.fc_text else
               "- No Lean statement exists: import what you need from Mathlib, define the objects of the source paper "
               "as plainly and literally as you can (an independent model will compare your definitions with the "
               "paper), and put `-- CLAIM: ours` above a theorem stating the problem's answer in full, or "
               "`-- CLAIM: partial` above a special case / weaker result. Keep definitions short and standard. Before "
               "any proof, add at least three `example` sanity tests that pin your definitions to values the source "
               "or a standard case gives (e.g. `example : sensitivity orFn3 = 3 := by decide`); the verifier rejects "
               "a file with our own statement and fewer than three.\n")
            +
            "- No sorry, admit, axiom, native_decide, implemented_by. `decide` / `decide +kernel` are fine.\n"
            "- Then run `py -3.12 scripts/verify.py " + rel + "` and fix whatever fails. Done means it prints VERIFIED.\n"
            "- If the full result is out of reach, prove the strongest honest GENERAL partial result (a weaker bound "
            "for all n, an infinite subclass) and mark it partial. A small-n table or a finite list of exact values is "
            "a stepping stone only: it is filed under results/minor/, not published (Josh 11/30: \"im only looking "
            "for important results\").\n"
            "- Add at the top a module docstring: what is proved, in plain words, and which parts are partial.\n"
            f"\nCHOSEN SKETCH (by {best}):\n{sketch}\n\nCROSSCHECK PLANS:\n{plan_txt}\n"
            "\nEnd your reply with one JSON object: "
            '{"verified": true|false, "kind": "full|counterexample|partial|none", "statement": "<what the Lean theorem '
            'says, one plain sentence>", "lessons": ["<short reusable Lean/Mathlib lesson>", ...]}')
    attempts = []
    for i, m in enumerate([x for x in lead_order if x in R.panel][:2]):
        prompt = base
        if attempts:
            prompt += ("\n\nA previous attempt by " + attempts[-1][0] + " did not verify. Its notes and the current "
                       f"file are your starting point; the verifier output:\n{attempts[-1][1][-4000:]}")
        def more(text):
            if not R.lean_path.exists():
                return ("The Lean file does not exist yet. Write it now and keep iterating with the compiler and "
                        f"`py -3.12 scripts/verify.py {rel}` until it prints VERIFIED. If the full claim will not go "
                        "through, prove the strongest honest special case and mark it partial.")
            rep_ = verifier.verify(R.lean_path)
            if rep_["ok"]:
                return None
            bad = json.dumps([c for c in rep_["checks"] if not c["ok"]], ensure_ascii=False)[-3500:]
            return ("Not verified yet. Keep fixing the file; these verifier checks fail:\n" + bad +
                    "\nIterate until verify.py prints VERIFIED, then end with the same JSON.")
        r = R.ask(m, f"formalize{i + 1}", prompt, timeout_min=75 if m == "claude" else 60, max_turns=150,
                  keep_going=more, nudges=3)
        j = models.extract_json(r.text) or {}
        for lesson in j.get("lessons") or []:
            R.notes.append(str(lesson))
        if R.lean_path.exists():
            rep = verifier.verify(R.lean_path)
            R.log(f"verify after {m}: {'VERIFIED' if rep['ok'] else 'not verified'}")
            if rep["ok"]:
                return m, rep, j
            attempts.append((m, json.dumps([c for c in rep["checks"] if not c["ok"]], ensure_ascii=False)))
        else:
            attempts.append((m, "no Lean file was written"))
    return None, None, {}


def phase_faithful(R, writer, rep):
    claims = rep["claims"]
    task = (f"\nTASK (independent statement review): You did not write this proof. Below is the Lean file. Using only "
            "the original problem (above) and this file, check: (1) does each `-- CLAIM` theorem state what its label "
            "says (full = the original problem, negation = its disproof, ours = the authors' own Lean statement of the "
            "full original problem, partial = a genuine special case of it)? For `ours`, compare every definition "
            "with the source paper line by line, and use label verified (or counterexample) only if it is the full problem. "
            "(2) are there hypotheses that make it vacuous or trivial, or definitions that change the meaning? Do not "
            "judge this by reading alone: where you can, write a scratch Lean file under work/ that imports the "
            "module and checks with `example ... := by decide` (or `#eval`) that each definition gives the known "
            "value on a small standard case, and that the theorem's hypotheses can all hold at once; run it with "
            "`lake env lean <file>` and report what passed and what failed in `issues`. "
            "(3) a one-sentence plain description of what is proved, suitable for a README. End with one JSON object: "
            '{"faithful": true|false, "label": "verified|partial|counterexample", "describe": "...", "issues": "..."}'
            f"\n\nClaims found by the verifier: {json.dumps(claims)}\n\n```lean\n{R.lean_path.read_text(encoding='utf-8')}\n```")
    # Two reviews in parallel: the checker (Gemini, else GPT) with the round's context, and a FRESH Fable session
    # that sees only the source problem and the Lean file, nothing from the round (Josh 11/29: "fable checking again
    # with no context"). Every review that answers must say faithful; a failed call is no vote, never yes or no.
    jobs = {}
    checker = R.checker() if R.checker() != writer else None
    if checker:
        jobs[checker] = R.context() + task
    if "claude" in R.panel:
        src = (f"SOURCE PROBLEM: {R.row['problem']}\nSOURCE: {R.row['source']}\n"
               + (f"formal-conjectures statement:\n```lean\n{R.fc_text}\n```\n" if R.fc_text else
                  "Read the source paper (URL above) for the exact statement.\n"))
        jobs["claude"] = src + task.replace("(above)", "(the SOURCE above; fetch the paper if needed)")
    if not jobs:
        return {}, None
    with cf.ThreadPoolExecutor(len(jobs)) as ex:
        futs = {m: ex.submit(R.ask, m, "faithful" if m != "claude" else "faithful-fresh", p, timeout_min=30,
                             max_turns=40) for m, p in jobs.items()}
        answers = {m: f.result() for m, f in futs.items()}
    votes = {m: models.extract_json(r.text) for m, r in answers.items() if r.ok}
    votes = {m: v for m, v in votes.items() if v}
    if not votes:
        return {}, None
    names = [models.PANEL[m]["label"] + (" (fresh session, no context)" if m == "claude" else "") for m in votes]
    j = {"faithful": all(v.get("faithful") for v in votes.values()),
         "label": min((str(v.get("label", "partial")) for v in votes.values()),
                      key=lambda x: {"partial": 0, "counterexample": 1, "verified": 1}.get(x, 0)),
         "describe": (votes.get("claude") or next(iter(votes.values()))).get("describe", ""),
         "issues": " | ".join(f"{models.PANEL[m]['label']}: {v.get('issues', '')}" for m, v in votes.items())}
    R.log("statement review: " + ", ".join(f"{m}={bool(v.get('faithful'))}" for m, v in votes.items()))
    return j, " + ".join(names)


def phase_novelty(R, describe):
    task = (f"\nTASK (novelty re-check): We have a Lean-verified result: {describe}\nSearch the literature (arXiv, the "
            "source, erdosproblems.com, OEIS, MathOverflow) for whether this exact result is already known or published. "
            + VENUES + " "
            'End with one JSON object: {"known": true|false, "where": "<url or empty>", "note": "..."}')
    r = R.first_ok(["claude", "gpt", "gemini"], "novelty", R.context() + task, timeout_min=20, max_turns=30)
    j = (models.extract_json(r.text) if r else None) or {}
    if j.get("known") and j.get("where") and not link_alive(j["where"]):
        j["known"], j["note"] = "unconfirmed", f"claimed prior work link did not load: {j['where']}"
    return j


def important(score):
    """True when the importance judge's score clears the publishing bar (Josh 11/30: "im only looking for important
    results"). A missing or unreadable score is never important."""
    try:
        return float(score) >= IMPORTANT_MIN
    except (TypeError, ValueError):
        return False


def minors(r):
    m = re.search(r"\((\d+) minor", r["status"])
    return int(m.group(1)) if m else 0


def phase_importance(R, describe):
    """A FRESH Fable session that sees only the source problem and the one-sentence description of the result, nothing
    from the round, scores how important it is. None when no judge answered (the result is then held, never published)."""
    if "claude" not in R.panel or not describe:
        return None
    prompt = (f"SOURCE PROBLEM: {R.row['problem']}\nSOURCE: {R.row['source']}\nFIELD: {R.row['field']}\n\n"
              f"RESULT (one sentence): {describe}\n\n"
              "TASK: Would a researcher in this field cite this as an important advance? Score 1-10 and explain.\n"
              "Scale: 9-10 settles or substantially advances a renowned problem; 7-8 a new general theorem, a better "
              "asymptotic bound or constant on a named problem, a counterexample to a named conjecture, or a new case of "
              "a renowned conjecture that papers would cite; 4-6 a modest special case or an incremental bound few would "
              "cite; 1-3 exact values for small n, a table a computer can enumerate, a special case nobody cites, or a "
              "known result. Judge the result, not the effort or the verification. Do not research at length.\n"
              "Also name the general statement researchers actually want here, if this result is only a step toward it.\n"
              'End with one JSON object: {"score": <1-10>, "why": "<2 lines>", "general_target": "<the general '
              'statement, one line>"}')
    r = R.ask("claude", "importance-fresh", prompt, timeout_min=15, max_turns=12)
    j = (models.extract_json(r.text) if r.ok else None) or {}
    try:
        j["score"] = float(j["score"])
    except (KeyError, TypeError, ValueError):
        return None
    R.log(f"importance (fresh Fable): {j['score']:g}/10 {str(j.get('why', ''))[:150]}")
    return j


def file_minor(R, label, writer, rep, faithful, openinfo, novelty, best, imp):
    """A verified result below the importance bar: write-up and Lean file go to results/minor/<slug>/ and the Lean
    module moves to LeanConjectures/Minor/ (still built and verifiable), out of README Results and the headline counts.
    Caller holds Lock. Returns the folder."""
    out = write_result(R, label, writer, rep, faithful, openinfo, novelty, best, base=MINOR_DIR, importance=imp)
    dest = REPO / "LeanConjectures" / "Minor" / R.lean_path.name
    dest.parent.mkdir(parents=True, exist_ok=True)
    if R.lean_path.exists():
        shutil.move(str(R.lean_path), str(dest))
    R.removed = [R.lean_path.relative_to(REPO).as_posix()]
    R.extra_paths = [dest.relative_to(REPO).as_posix(), out.relative_to(REPO).as_posix()]
    return out


# ---------- write-up ----------

def reply_of(path):
    try:
        return path.read_text(encoding="utf-8").split("=== REPLY ===", 1)[1].strip()
    except (OSError, IndexError):
        return ""


def write_records(R, out):
    """PROOF.md, REVIEW.md, PRIOR_AUDIT.md from the round's own records (the layout of solved-conjectures' result
    folders, Josh 11/29: "make sure our repo is setup like ... solved-conjectures")."""
    d = R.dir
    sk = [(p.stem.split("-", 1)[1], reply_of(p)) for p in sorted(d.glob("sketch-*.md"))]
    sketch_files = sorted(R.work.glob("sketch-*.md")) if R.work.exists() else []
    proof = ["# Proof", "", f"The Lean file [`{R.lean_path.name}`]({R.lean_path.name}) is the proof of record; "
             "this page keeps the written argument the Lean proof was built from.", ""]
    for f in sketch_files:
        proof += [f"## Written sketch ({f.stem.split('-', 1)[-1]})", "", f.read_text(encoding="utf-8"), ""]
    if not sketch_files:
        for m, t in sk:
            proof += [f"## Sketch by {models.PANEL.get(m, {}).get('label', m)}", "", t, ""]
    (out / "PROOF.md").write_text("\n".join(proof), encoding="utf-8")
    rev = ["# Reviews", "", "Every review the round ran, in order. A failed model call is recorded as no vote.", ""]
    for role in ("check", "crosscheck", "faithful", "faithful-fresh"):
        for p in sorted(d.glob(f"{role}-*.md")):
            m = p.stem[len(role) + 1:]
            who = models.PANEL.get(m, {}).get("label", m) + (" (fresh session, no round context)" if role == "faithful-fresh" else "")
            rev += [f"## {role} · {who}", "", reply_of(p) or "(no answer)", ""]
    (out / "REVIEW.md").write_text("\n".join(rev), encoding="utf-8")
    pa = ["# Prior-art audit", "", "What was searched before and after the proof. A clean search is not a priority "
          "claim: unindexed and private work can exist.", ""]
    dos = R.work / "dossier.md"
    if dos.exists():
        pa += ["## Dossier (collected automatically before any model call)", "", dos.read_text(encoding="utf-8"), ""]
    for role in ("open", "novelty"):
        for p in sorted(d.glob(f"{role}-*.md")):
            pa += [f"## {role} check · {models.PANEL.get(p.stem[len(role) + 1:], {}).get('label', '')}", "", reply_of(p), ""]
    (out / "PRIOR_AUDIT.md").write_text("\n".join(pa), encoding="utf-8")


def write_result(R, label, writer, rep, faithful, openinfo, novelty, best, base=None, importance=None):
    out = (base or REPO / "results") / R.slug
    out.mkdir(parents=True, exist_ok=True)
    lean_rel = ("LeanConjectures/Minor/" if base == MINOR_DIR else "LeanConjectures/") + R.lean_path.name
    imp_txt = ""
    if importance:
        imp_txt = (f"\n**Importance (fresh Fable judge, sees only the problem and the sentence below):** "
                   f"{importance.get('score', 0):g}/10. {importance.get('why', '')}\n")
        if base == MINOR_DIR:
            imp_txt += ("\n> **Minor result / stepping stone.** Below the publishing bar of "
                        f"{IMPORTANT_MIN}/10, so it is not in the README results or the counts. The open target is the "
                        f"general statement: {importance.get('general_target', '') or R.row['problem']}\n")
    shutil.copy2(R.lean_path, out / R.lean_path.name)
    try:
        write_records(R, out)
    except Exception as e:  # noqa: BLE001
        R.log(f"records: {e!r}")
    roles = "\n".join(f"- {models.PANEL[m]['label']}: {', '.join(rs)}" for m, rs in R.did.items())
    srcs = "\n".join(f"- {u}" for u in openinfo.get("sources", [])) or "- (none confirmed)"
    checks = "\n".join(f"- {'✅' if c['ok'] else '❌'} {c['check']}" for c in rep["checks"])
    known = ""
    if novelty.get("known"):
        known = f"\n> **Note:** a later search found this may already be known: {novelty.get('where')}. {novelty.get('note', '')}\n"
    (out / "README.md").write_text(f"""# {R.row['problem']}

**Status:** {label} · **Source:** {R.row['source']} · **Field:** {R.row['field']}
{known}{imp_txt}
## What was proved

{faithful.get('describe') or '(see the Lean file)'}

Lean file: [`{R.lean_path.name}`]({R.lean_path.name}) (also built as `{lean_rel[:-5].replace('/', '.')}`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `{R.fc.relative_to(FC).as_posix() if R.fc else 'ours'}` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

{checks}
- Independent statement review ({faithful.get('_by') or 'model'}): {'faithful' if faithful.get('faithful') else 'issues'}. {faithful.get('issues') or ''}

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py {lean_rel}`

## Who did what

Plan picked in the crosscheck: {models.PANEL[best]['label'] if best else '-'}. Lean proof: {models.PANEL[writer]['label']}.
{roles}

## Why we believe it was open

{srcs}

{openinfo.get('note', '')}

Round log date: {dt.date.today().isoformat()}.
""", encoding="utf-8")
    return out




def add_history(line):
    h = REPO / "HISTORY.md"
    marker = "One line per round, newest first.\n"
    text = h.read_text(encoding="utf-8") if h.exists() else "# History\n\n" + marker
    i = text.find(marker)
    if i < 0:
        text, i = text.rstrip() + "\n\n" + marker, len(text.rstrip()) + 2
    j = i + len(marker)
    h.write_text(text[:j] + "\n" + line + "\n" + text[j:].lstrip("\n"), encoding="utf-8")


def add_lessons(R):
    if not R.notes:
        return
    text = LESSONS.read_text(encoding="utf-8") if LESSONS.exists() else (
        "# Lessons\n\nShort, reusable notes from earlier rounds. Every round reads the end of this file.\n")
    text += f"\n## {dt.date.today().isoformat()} {R.slug}\n" + "".join(f"- {clean(n)}\n" for n in R.notes[:8])
    LESSONS.write_text(text, encoding="utf-8")


def commit(R, msg, keep_lean=False):
    """Commit only this round's files plus the shared pages (caller holds Lock), then push."""
    site_gen.build()
    paths = ["TABLE.md", "README.md", "HISTORY.md", "LESSONS.md", "CONTENTS.md", "docs", f"results/{R.slug}"]
    if keep_lean:
        paths.append(R.lean_path.relative_to(REPO).as_posix())
    paths += getattr(R, "extra_paths", [])
    for p in getattr(R, "removed", []):  # moved away (a minor result's Lean file): stage the removal if it was tracked
        git("rm", "--cached", "-q", "--ignore-unmatch", "--", p)
    git("add", "--", *[p for p in paths if (REPO / p).exists()])
    trailer = "Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" if "claude" in getattr(R, "did", {}) else ""
    c = git("commit", "-m", msg + ("\n\n" + trailer if trailer else ""))
    R.log(f"commit: {c.stdout.strip().splitlines()[0] if c.stdout.strip() else c.stderr.strip()[:200]}")
    if R.push:
        p = git("push", "origin", "HEAD")
        if p.returncode != 0:  # another round pushed first: rebase onto it and retry once
            git("pull", "--rebase", "origin", "main")
            p = git("push", "origin", "HEAD")
        R.log(f"push: {'ok' if p.returncode == 0 else p.stderr.strip()[:300]}")


def update_row(problem, **fields):
    """Re-read TABLE.md, change one row, write it (caller holds Lock)."""
    t = read_table()
    for r in t["rows"]:
        if r["problem"] == problem:
            r.update({k.replace("_", " "): clean(v) for k, v in fields.items()})
    write_table(t)


def prebuild(R):
    """Build the formal-conjectures module once, under the lock, so parallel rounds never race on shared oleans."""
    targets = ([R.fc_mod] if R.fc_mod else []) + ["LeanConjectures.Check"]
    with Lock("build", stale_s=5400):
        p = subprocess.run([verifier.LAKE, "build", *targets], cwd=REPO, capture_output=True,
                           text=True, encoding="utf-8", errors="replace", env=models.env(), timeout=5400)
    R.log(f"prebuild {R.fc_mod}: {'ok' if p.returncode == 0 else 'FAILED ' + (p.stdout + p.stderr)[-500:]}")
    return p.returncode == 0


def run(claude_mode="auto", rank=None, push=True, dry=False):
    if rank is None and not dry:
        done = review_pending(claude_mode, push)
        if done:
            return done
    with Lock():
        t = read_table()
        row = pick(t, rank)
        if not row:
            print("nothing queued")
            return {"result": "idle"}
        if dry:
            R = Round(row, claude_allowed(claude_mode), push)
            print(R.context()[:3000])
            return {"result": "dry"}
        prev_status = row["status"]
        row["status"] = "working"
        write_table(t)
    lease = None
    claude_ok = claude_allowed(claude_mode)
    if claude_mode == "auto":
        # Josh 11/29: "we are still using gemini instead of fable": a round that finds both Claude slots busy waits for
        # one (up to 40 min) instead of running on Gemini alone; only a week that is over pace runs without Fable
        import time as _t
        for _ in range(40):
            if claude_ok:
                lease = claim_lease(f"crosscheck:{slug_of(row)}")
                if lease:
                    break
            if not slots_busy():
                break
            _t.sleep(60)
            claude_ok = claude_allowed(claude_mode)
        claude_ok = lease is not None
    R = Round(row, claude_ok, push)
    R.prev_status = prev_status
    try:
        return _run(R, prev_status)
    except Exception as e:  # never leave a row stuck on "working"
        R.log(f"round crashed: {e!r}")
        with Lock():
            update_row(row["problem"], status=prev_status)
        raise
    finally:
        release_lease(lease)


def deep_campaign(R, prev_status):
    """A long Fable campaign on one concrete target: hours of compute, a persistent work folder, Lean at the end."""
    row = R.row
    n = campaigns({"status": prev_status}) + 1
    target = re.search(r"DEEP TARGET: (.*?)(?: ROUTE: (.*))?$", row["notes"])
    tgt, route = (target.group(1), target.group(2) or "") if target else (row["notes"], "")
    R.log(f"deep campaign {n}/3 on: {tgt[:150]}")
    import dossier
    try:
        R.dossier = dossier.build(row, R.work)
    except Exception:  # noqa: BLE001
        R.dossier = ""
    built = prebuild(R)
    camp = R.work / "campaign.md"
    prior = camp.read_text(encoding="utf-8")[-6000:] if camp.exists() else "(first campaign)"
    rel = R.lean_path.relative_to(REPO).as_posix()
    prompt = (R.context() + f"""
TASK (DEEP CAMPAIGN {n} of at most 3, hours of budget): attack this single target until it is settled or you have
exhausted the route.
TARGET: {tgt}
ROUTE: {route}
Earlier campaigns' log (work/{R.slug}/campaign.md):
{prior}

How to work:
- Everything you need from before is in work/{R.slug}/ (scripts, logs, sketches). Build on it; don't redo it.
- Run the real computation now: SAT/ILP/exhaustive search with symmetry breaking, run for as long as it needs (hours
  are fine), at most 8 cores and 8 GB RAM. Use a solver that emits a certificate when it proves infeasibility
  (e.g. cadical/kissat with DRAT/LRAT), so the result can be checked.
- Every ~30 minutes append a dated progress note to work/{R.slug}/campaign.md (what ran, what it showed, next step).
- If you settle the target with an explicit witness or a short certificate, write {rel} with the definitions, at
  least three `example` sanity tests, and `-- CLAIM: ours` / `-- CLAIM: partial` above the theorem, proved with
  `decide` / `decide +kernel` on the witness, and run `py -3.12 scripts/verify.py {rel}` until it prints VERIFIED.
  A solver "infeasible" without a Lean-checked certificate is progress for campaign.md, not a result.
- Before writing the Lean file, re-check the dossier and search once more that the exact claim is not already known.
- Important results only (Josh 11/30: "im only looking for important results"): the target is the general statement
  or a better general bound. Small-n values and enumerated tables are evidence for it, never the result; a fresh
  judge scores importance and anything below 7/10 goes to results/minor/, not to the published Results.
End with one JSON object: {{"settled": true|false, "verified": true|false, "claim": "...", "progress": "<3 lines>",
"next": "<what campaign {n + 1} should do, or empty if the route is exhausted>"}}""")
    def more(text):
        j = models.extract_json(text) or {}
        if j.get("settled") or not (j.get("next") or "").strip():
            return None
        return (f"Continue the campaign now, in this session, with the next step you named: {j['next']}\n"
                "Keep appending progress to campaign.md and end with the same JSON.")
    r = R.ask("claude", f"deep{n}", prompt, timeout_min=330, max_turns=800, keep_going=more, nudges=3)
    j = models.extract_json(r.text) or {}
    with open(camp, "a", encoding="utf-8") as f:
        f.write(f"\n## Campaign {n} ({dt.datetime.now():%Y-%m-%d %H:%M})\n{j.get('progress', r.text[-1500:])}\n"
                f"Next: {j.get('next', '')}\n")
    tried_txt = ", ".join(sorted(set(filter(None, row["models tried"].split(", "))) | set(R.did)))
    if built and R.lean_path.exists():
        rep_ = verifier.verify(R.lean_path)
        R.log(f"deep verify: {'VERIFIED' if rep_['ok'] else 'not verified'}")
        if rep_["ok"]:
            return finish(R, "claude", rep_, {"sources": [], "note": "open check done when the campaign was set up"},
                          "claude", tried_txt)
    nxt = (j.get("next") or "").strip()
    with Lock():
        if nxt and n < 3:
            update_row(row["problem"], status=f"deep ({n} campaigns)", models_tried=tried_txt,
                       notes=f"DEEP TARGET: {tgt} ROUTE: {nxt}"[:600])
        else:
            update_row(row["problem"], status="parked", models_tried=tried_txt,
                       notes=f"deep target not settled after {n} campaigns: {tgt}"[:400])
        add_history(f"- {dt.date.today().isoformat()} {row['problem']}: deep campaign {n} (Claude Fable 5.2): "
                    f"{(j.get('progress') or 'no report')[:220]}")
        commit(R, f"Deep campaign {n} on {R.slug}")
    return {"result": "deep", "slug": R.slug, "campaign": n}


def _run(R, prev_status):
    row = R.row
    R.log(f"round start: #{row['rank']} {row['problem']} panel={R.panel}")
    if prev_status.startswith("deep"):
        if "claude" not in R.panel:
            with Lock():
                update_row(row["problem"], status=prev_status)
            return {"result": "requeued", "slug": R.slug}
        return deep_campaign(R, prev_status)
    # phase 0, free: is another AI effort already on it? (Josh 11/29: "make sure we arent wasting compute on things
    # others are regularlly tackling")
    import crowd
    c = crowd.check(row)
    R.log(f"crowd check: {'CROWDED' if c['crowded'] else 'clear'} ({crowd.summary(c)})")
    if c["crowded"]:
        with Lock():
            update_row(row["problem"], status="skip (others on it)",
                       notes=f"crowd check {dt.date.today()}: {crowd.summary(c)}"[:300])
            add_history(f"- {dt.date.today().isoformat()} {row['problem']}: skipped before any model call, other AI "
                        f"efforts are on it ({crowd.summary(c)[:200]})")
            commit(R, f"Skip {R.slug}: others are working on it")
        return {"result": "skip", "slug": R.slug}
    # everything already written on it, before any model call (Josh 11/29: "make sure you get all context on a topic")
    import dossier
    try:
        R.dossier = dossier.build(row, R.work)
        R.log(f"dossier: {R.dossier.count(chr(10))} lines, {R.dossier.count('- ')} items")
    except Exception as e:  # noqa: BLE001
        R.dossier = ""
        R.log(f"dossier failed: {e!r}")
    built = prebuild(R)

    openinfo = phase_open(R)
    if openinfo.get("open") is False and openinfo.get("sources"):
        with Lock():
            update_row(row["problem"], status="skip (already solved)",
                       notes=f"{openinfo.get('solved_by', '')} {openinfo['sources'][0]}")
            add_history(f"- {dt.date.today().isoformat()} {row['problem']}: skipped, already settled "
                        f"({openinfo['sources'][0]})")
            commit(R, f"Skip {R.slug}: already settled")
        return {"result": "skip", "slug": R.slug}

    if openinfo.get("open") is None or len(openinfo.get("sources") or []) < 2:
        R.log("open check gave fewer than two live sources: back to the queue")
        with Lock():
            update_row(row["problem"], status=prev_status)
        return {"result": "requeued", "slug": R.slug}
    sketches = phase_sketch(R, openinfo)
    best, plans = phase_crosscheck(R, sketches)
    # Fable leads the Lean work when the pace allows it; otherwise the author of the winning plan does
    # Fable proves and, if the first try fails, tries again fresh (Josh 11/29: more Fable usage than Gemini);
    # without Claude the lead is Gemini, then GPT
    lead = ["claude", "claude"] if R.claude_ok else ["gemini", "gpt"]
    if best in lead and not R.claude_ok:
        lead.remove(best)
        lead.insert(0, best)
    writer, rep, fj = phase_formalize(R, best, sketches, plans, lead) if (best and built) else (None, None, {})
    tried = sorted(set(R.did))
    tried_txt = ", ".join(sorted(set(filter(None, row["models tried"].split(", "))) | set(tried)))
    today = dt.date.today().isoformat()

    if writer and rep:
        return finish(R, writer, rep, openinfo, best, tried_txt)

    # no proof this round: if the lead named a concrete breakthrough target, it becomes a deep campaign
    for m, r in sketches.items():
        j = (models.extract_json(r.text) if r.ok else None) or {}
        if j.get("deep_target"):
            if R.lean_path.exists():
                att = REPO / "work" / "attempts"
                att.mkdir(parents=True, exist_ok=True)
                shutil.move(str(R.lean_path), str(att / f"{R.stamp}-{R.lean_path.name}"))
            with Lock():
                update_row(row["problem"], status="deep (0 campaigns)", models_tried=tried_txt,
                           notes=f"DEEP TARGET: {j['deep_target']} ROUTE: {j.get('deep_route', '')}"[:600])
                add_history(f"- {today} {row['problem']}: no proof yet; deep campaign queued on "
                            f"{j['deep_target'][:200]}")
                add_lessons(R)
                commit(R, f"Queue deep campaign on {R.slug}")
            return {"result": "deep queued", "slug": R.slug}

    # failed round: record what was tried, push the row down, park it after two failures
    summary = "; ".join(f"{m}: {(models.extract_json(r.text) or {}).get('summary', '')[:90]}"
                        for m, r in sketches.items() if r.ok) or "no sketch came back"
    n = tries(row) + 1 if prev_status.startswith("failed") else 1
    if R.lean_path.exists():
        att = REPO / "work" / "attempts"
        att.mkdir(parents=True, exist_ok=True)
        shutil.move(str(R.lean_path), str(att / f"{R.stamp}-{R.lean_path.name}"))
    with Lock():
        update_row(row["problem"], status="parked" if n >= 2 else f"failed ({n} tries)", models_tried=tried_txt,
                   notes=f"tried {today}: {summary}"[:300])
        add_history(f"- {today} {row['problem']}: no verified result "
                    f"({', '.join(models.PANEL[m]['label'] for m in tried) or 'no model answered'})")
        add_lessons(R)
        commit(R, f"Round on {R.slug}: no verified result")
    return {"result": "failed", "slug": R.slug}


def finish(R, writer, rep, openinfo, best, tried_txt):
    """After Lean verified: independent statement review, novelty check, write-up, commit."""
    row, today = R.row, dt.date.today().isoformat()
    faithful, by = phase_faithful(R, writer, rep)
    if not by:
        # nobody but the writer could review (other plans out of usage, no Claude slot): hold it, never fail it
        if row["status"].startswith("needs review"):
            # already held: no new history line or commit (11/30: 227 identical commits in one morning)
            R.log("review still pending: no reviewer answered")
            return {"result": "needs review", "slug": R.slug, "writer": writer, "repeat": True}
        with Lock():
            update_row(row["problem"], status="needs review", models_tried=tried_txt,
                       notes=f"Lean-verified by {writer}; waiting for an independent statement review "
                             f"(LeanConjectures/{R.lean_path.name})")
            add_history(f"- {today} {row['problem']}: Lean proof by {models.PANEL[writer]['label']} verified; "
                        "independent statement review pending")
            add_lessons(R)
            commit(R, f"Lean-verified, review pending: {R.slug}", keep_lean=True)
        return {"result": "needs review", "slug": R.slug, "writer": writer}
    faithful["_by"] = by
    kinds = {c["kind"] for c in rep["claims"]}
    rev = str(faithful.get("label", "partial"))
    if not faithful.get("faithful"):
        label = "not verified"
    elif "negation" in kinds:
        label = "counterexample"
    elif "full" in kinds:
        label = "verified"
    elif "ours" in kinds and rev in ("verified", "counterexample"):
        label = rev  # our own statement of the full problem, accepted by the independent review
    else:
        label = "partial"
    novelty = phase_novelty(R, faithful.get("describe", "")) if label != "not verified" else {}
    # importance gate (Josh 11/30: "im only looking for important results"): a fresh Fable session that sees only the
    # source problem and the one-sentence description scores it; only IMPORTANT_MIN or more is published
    imp = None
    if label != "not verified" and not novelty.get("known"):
        imp = phase_importance(R, faithful.get("describe", ""))
        if imp is None:
            if row["status"].startswith("needs review"):
                R.log("importance review still pending: no fresh judge answered")
                return {"result": "needs review", "slug": R.slug, "writer": writer, "repeat": True}
            with Lock():
                update_row(row["problem"], status="needs review", models_tried=tried_txt,
                           notes=f"Lean-verified by {writer}; waiting for the importance review "
                                 f"(LeanConjectures/{R.lean_path.name})")
                add_history(f"- {today} {row['problem']}: Lean proof by {models.PANEL[writer]['label']} verified and "
                            "reviewed; importance review pending")
                add_lessons(R)
                commit(R, f"Lean-verified, importance review pending: {R.slug}", keep_lean=True)
            return {"result": "needs review", "slug": R.slug, "writer": writer}
    with Lock():
        if imp is not None and not important(imp["score"]):
            # a stepping stone: kept and verifiable under results/minor/, the problem stays open for the general version
            out = file_minor(R, f"minor ({label})", writer, rep, faithful, openinfo, novelty, best, imp)
            prev = getattr(R, "prev_status", row["status"])
            n = minors({"status": prev}) + 1
            target = imp.get("general_target") or row["problem"]
            update_row(row["problem"], status=f"queued ({n} minor result{'s' if n > 1 else ''} kept)" if n < 2
                       else "parked (minor results only)", models_tried=tried_txt,
                       notes=f"GENERAL TARGET: {target}. Stepping stone, not published: [minor result]"
                             f"({out.relative_to(REPO).as_posix()}/) {faithful.get('describe', '')}"[:600])
            add_history(f"- {today} {row['problem']}: Lean-verified {label} result by {models.PANEL[writer]['label']} "
                        f"kept as a minor stepping stone (importance {imp['score']:g}/10, below {IMPORTANT_MIN}; not "
                        f"counted). {faithful.get('describe', '')[:160]}")
            add_lessons(R)
            commit(R, f"Minor result (importance {imp['score']:g}/10), not published: {R.slug}")
            return {"result": "minor", "slug": R.slug, "writer": writer, "importance": imp["score"]}
        if label == "not verified":
            n = tries({"status": getattr(R, "prev_status", "")}) + 1
            update_row(row["problem"], status="parked" if n >= 2 else f"failed ({n} tries)", models_tried=tried_txt,
                       notes=f"Lean checked, statement review objected: {faithful.get('issues', '')}"[:300])
            add_history(f"- {today} {row['problem']}: Lean proof by {models.PANEL[writer]['label']} "
                        "rejected by the independent statement review")
            keep = False
        elif novelty.get("known"):
            # prior work found (or claimed and not yet ruled out): never published as a discovery (Fable research:
            # solved-conjectures withdrew 24 results this way). The folder keeps the proof and the evidence.
            write_result(R, "prior work found", writer, rep, faithful, openinfo, novelty, best)
            update_row(row["problem"], status="prior work found", models_tried=tried_txt,
                       notes=f"[details](results/{R.slug}/) our Lean {label} result; prior work: {novelty.get('where', '')}"[:300])
            add_history(f"- {today} {row['problem']}: Lean-verified {label} result by {models.PANEL[writer]['label']}, "
                        f"not counted: prior work found ({novelty.get('where', '')}).")
            label, keep = "prior work found", True
        else:
            write_result(R, label, writer, rep, faithful, openinfo, novelty, best, importance=imp)
            update_row(row["problem"], status=label, models_tried=tried_txt,
                       notes=f"[result](results/{R.slug}/) {faithful.get('describe', '')}"[:300])
            add_history(f"- {today} {row['problem']}: **{label}**. {faithful.get('describe', '')[:200]} "
                        f"Lean proof: {models.PANEL[writer]['label']}; statement review: {by}"
                        + (f"; importance {imp['score']:g}/10." if imp else "."))
            keep = True
        add_lessons(R)
        commit(R, f"{label}: {R.slug}", keep_lean=keep)
    return {"result": label, "slug": R.slug, "writer": writer}


REVIEW_RETRY_MIN = 30


def review_pending(claude_mode="auto", push=True):
    """Finish a 'needs review' row once an independent reviewer is available. None when there is nothing to do."""
    t = read_table()
    rows = [r for r in t["rows"] if r["status"].startswith("needs review")]
    # Josh 11/30: "make sure the lean dispatcher optimizes for time spent actually working on the problems". A review
    # nobody could answer is retried at most every REVIEW_RETRY_MIN, so rounds go to real problems in between (229
    # rounds on 11/30 only retried one stuck review).
    tried = STATE / "review-tried.json"
    try:
        last = json.loads(tried.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        last = {}
    now = time.time()
    rows = [r for r in rows if now - last.get(slug_of(r), 0) > REVIEW_RETRY_MIN * 60]
    for row in rows:
        last[slug_of(row)] = now
        tried.write_text(json.dumps(last), encoding="utf-8")
        m = re.search(r"Lean-verified by (\w+)", row["notes"])
        writer = m.group(1) if m else "gemini"
        claude_ok = claude_allowed(claude_mode)
        lease = claim_lease(f"crosscheck-review:{slug_of(row)}") if claude_ok and claude_mode == "auto" else None
        R = Round(row, claude_ok and (lease is not None or claude_mode == "yes"), push)
        try:
            if not [x for x in R.panel if x != writer] or not R.lean_path.exists():
                continue
            R.log(f"review start: {row['problem']} (Lean by {writer}) panel={R.panel}")
            rep = verifier.verify(R.lean_path)
            if not rep["ok"]:
                R.log("re-verify failed; leaving it for a normal round")
                with Lock():
                    update_row(row["problem"], status="failed (1 tries)", notes="Lean file no longer verifies")
                    commit(R, f"Review: {R.slug} no longer verifies")
                return {"result": "failed", "slug": R.slug}
            res = finish(R, writer, rep, {"sources": [], "note": "open check done in the first round"}, writer,
                         row["models tried"])
            if res.get("repeat"):
                continue  # still no reviewer: this round works on a problem instead
            return res
        finally:
            release_lease(lease)
    return None


def slots_busy():
    """True when the pace would allow Claude and only the slot cap stops it (worth waiting for)."""
    try:
        p = subprocess.run(["py", "-3.12", str(PACE), "--lean"], capture_output=True, text=True, timeout=60)
        return "slots busy" in p.stdout or '"claude": true' in p.stdout
    except Exception:
        return False


def claude_allowed(mode):
    if mode in ("yes", "no"):
        return mode == "yes"
    try:
        p = subprocess.run(["py", "-3.12", str(PACE), "--lean"], capture_output=True, text=True, timeout=60)
        j = json.loads(p.stdout.strip().splitlines()[-1])
        print(f"pace: {j}", flush=True)
        return bool(j.get("claude"))
    except Exception as e:
        print(f"pace check failed ({e}): no Claude this round", flush=True)
        return False


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    mode = a[a.index("--claude") + 1] if "--claude" in a else "auto"
    rank = int(a[a.index("--rank") + 1]) if "--rank" in a else None
    res = run(mode, rank=rank, push="--no-push" not in a, dry="--dry" in a)
    print("ROUND RESULT " + json.dumps(res), flush=True)
