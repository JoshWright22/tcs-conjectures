"""Self-repair for the loop (Josh 11/29: "we need to be very sure that firefighter doesnt break or when it does the
agents can fix it").

    py -3.12 scripts/fixer.py <round-output-file> [--kind crash|firefighter]

Reads a failed round's output, decides whether the failure is ours (a Python traceback in scripts/), firefighter's
(it failed before or around our command), or the work itself (no fix needed), and for the first two starts a repair
agent: GPT-6.2 through T3 (free), falling back to Claude Fable 5.2 when the pace allows. The agent may edit only
scripts/ in this repo, must pass a self-test, then commits and pushes. Firefighter's own install and config are never
changed (shared-machine rule): for firefighter faults the agent diagnoses with `firefighter doctor` / `status` and,
if firefighter is broken, writes the reason to %LOCALAPPDATA%\\crosscheck\\ff-broken.txt so the loop runs rounds
directly until a later health check passes. At most one repair per hour; every attempt is logged to fixes.jsonl.
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import models  # noqa: E402

STATE = Path(os.environ.get("LOCALAPPDATA", str(Path.home()))) / "crosscheck"
LOG = STATE / "fixes.jsonl"
PACE = Path("C:/Users/awsom/Projects/Claude-General/_Tools/usage/pace.py")


def classify(text):
    if "Traceback (most recent call last)" in text and ("scripts\\" in text or "scripts/" in text):
        return "crash"
    ff_bad = ("firefighter" in text.lower() or "◆" in text) and "ROUND RESULT" not in text
    if ff_bad or not text.strip():
        return "firefighter"
    return "none"


def recent_fix(minutes=60):
    try:
        last = json.loads(LOG.read_text(encoding="utf-8").strip().splitlines()[-1])
        return time.time() - last["t"] < minutes * 60
    except Exception:
        return False


def brief(kind, text):
    tail = text[-6000:]
    common = ("You are the repair agent for the unattended tcs-conjectures loop in this repo (current directory). "
              "A round just failed; the end of its output is below. Rules: edit only files under scripts/; never edit "
              "TABLE.md, results/, LeanConjectures/ or anything outside this repo; never change firefighter's install, "
              "config or queue (it is shared by other agents and the human; read-only commands like `firefighter "
              "doctor`, `firefighter status`, `firefighter show <id>` are fine); never post anywhere or open PRs. ")
    if kind == "crash":
        task = ("Find the bug in scripts/ that caused this traceback, fix it with the smallest change, then run "
                "`py -3.12 -m pyflakes scripts`, `py -3.12 scripts/selftest.py` and `py -3.12 scripts/round.py --dry --claude no` (all must succeed). "
                "Then `git add scripts` and `git commit -m \"Fix loop crash: <what>\"` and `git push origin HEAD`. ")
    else:
        task = ("The failure looks like firefighter's, not ours. Run `firefighter doctor` and `firefighter status`, "
                "read the output above, and decide: (a) a transient refusal/queue/preemption: do nothing; (b) our "
                "invocation is wrong (flags, lease too short, a missing --evict or --minutes) in scripts/run_loop.ps1: "
                "fix it, run `py -3.12 -m pyflakes scripts`, commit and push as above; (c) firefighter itself is broken "
                "(crashes, missing exe, guard down): write one line saying why to "
                "%LOCALAPPDATA%\\crosscheck\\ff-broken.txt so the loop runs rounds directly; don't try to repair it. ")
    return common + task + ("End with one JSON object: {\"cause\": \"...\", \"action\": \"fixed|none|ff-broken\", "
                            "\"commit\": \"<sha or empty>\"}\n\n=== ROUND OUTPUT (tail) ===\n" + tail)


def claude_ok():
    try:
        p = subprocess.run(["py", "-3.12", str(PACE), "--lean"], capture_output=True, text=True, timeout=60)
        return json.loads(p.stdout.strip().splitlines()[-1]).get("claude", False)
    except Exception:
        return False


def main(path, kind=None):
    text = Path(path).read_text(encoding="utf-8", errors="replace") if Path(path).exists() else ""
    kind = kind or classify(text)
    rec = {"t": time.time(), "when": time.strftime("%Y-%m-%d %H:%M"), "file": str(path), "kind": kind}
    if kind == "none":
        rec["action"] = "no fix needed"
    elif recent_fix():
        rec["action"] = "skipped: a repair ran within the hour"
    else:
        order = (["claude"] if claude_ok() else []) + ["gemini", "gpt"]  # Josh 11/29: Fable, then Gemini, then GPT
        for m in [x for x in order if models.available(x)]:
            r = models.call(m, brief(kind, text), f"loop repair ({kind})", timeout_min=40, max_turns=60, git=True)
            if r.ok:
                rec.update({"by": m, "reply": (models.extract_json(r.text) or {"raw": r.text[-400:]})})
                break
        else:
            rec["action"] = "no repair agent answered"
    STATE.mkdir(parents=True, exist_ok=True)
    with open(LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print(json.dumps(rec, ensure_ascii=False))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    main(a[0], a[a.index("--kind") + 1] if "--kind" in a else None)
