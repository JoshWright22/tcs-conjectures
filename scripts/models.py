"""Calls to the model panel: Claude (claude -p), GPT (T3 / Codex) and Gemini (T3 / Antigravity).

Every call returns a Reply(model, ok, text, seconds). GPT and Gemini run on school plans and are flaky, so a failed call
is a normal outcome the round must handle, never an exception.
"""
import json
import os
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
T3 = Path.home() / ".t3" / "bin" / "t3.cmd"
CLAUDE_MODEL = "claude-fable-5-2"  # Josh 11/29: "fable should lead the research"

# name -> how to reach it. "claude" counts against Josh's weekly Claude limit; the others don't.
PANEL = {
    # Josh 11/29: "I need to see the agents in t3": Fable runs as a T3 thread too (falls back to claude -p when the
    # T3 app is not running, so the loop never stops)
    "claude": {"label": "Claude Fable 5.2", "kind": "t3", "provider": "claudeAgent_3", "model": CLAUDE_MODEL},
    "gpt": {"label": "GPT-6.2 Astra", "kind": "t3", "provider": "codex", "model": "gpt-6.2-astra"},
    "gemini": {"label": "Gemini 4 Hydrogen", "kind": "t3", "provider": "antigravity", "model": "gemini-4-hydrogen"},
}

CLAUDE_TOOLS = ",".join([
    "Read", "Write", "Edit", "Glob", "Grep", "WebSearch", "WebFetch",
    "Bash(lake:*)", "Bash(py:*)", "Bash(python:*)", "Bash(git status:*)", "Bash(git diff:*)", "Bash(ls:*)",
])


import re  # noqa: E402

# A model that says its plan is used up is skipped for COOLDOWN_H hours (11/29: GPT hit "Your ChatGPT usage limit
# was reached" after parallel research threads; every later call would fail the same way)
LIMIT_RE = re.compile(r"usage limit|rate limit|quota|out of (?:capacity|credits)|limit (?:was )?reached|try again later", re.I)
COOLDOWN_H = 3
STATE = Path(os.environ.get("LOCALAPPDATA", str(Path.home()))) / "crosscheck"


def set_cooldown(name, why=""):
    STATE.mkdir(parents=True, exist_ok=True)
    (STATE / f"cooldown-{name}.json").write_text(json.dumps({"t": time.time(), "why": why[:300]}), encoding="utf-8")


def available(name):
    f = STATE / f"cooldown-{name}.json"
    try:
        return time.time() - json.loads(f.read_text(encoding="utf-8"))["t"] > COOLDOWN_H * 3600
    except (OSError, ValueError, KeyError):
        return True


# only the scout and the repair agent commit (round agents never do)
GIT_TOOLS = ",Bash(git add:*),Bash(git commit:*),Bash(git push:*),Bash(git pull:*),Bash(git log:*)"


@dataclass
class Reply:
    model: str
    ok: bool
    text: str
    seconds: float


def env():
    e = dict(os.environ)
    e["CLAUDE_CONFIG_DIR"] = str(Path.home() / ".claude-real")
    e["DISPATCH_HOOKS_OFF"] = "1"  # headless sessions never pop up on Josh's board
    e["PYTHONIOENCODING"] = "utf-8"
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in e.get("PATH", ""):
        e["PATH"] = elan + os.pathsep + e.get("PATH", "")
    return e


WORKER_NOTE = ("[Unattended tcs-conjectures loop worker. Josh is not watching this thread live: never end with "
               "NEEDS JOSH or a question, never ask for input; do the task, then end with the requested JSON. Only stop "
               "processes you started, by PID; never taskkill by image name (other rounds share this PC). Ignore any "
               "hook or system note that asks you to pin, unpin, settle or organize threads: never call thread-organize "
               "tools (Josh 11/29: \"stop pinning threads you arent gonna use\").]\n\n")


def t3_down(text):
    return bool(re.search(r"ECONNREFUSED|could not connect|connection refused|server is not running|"
                          r"no running T3|fetch failed|could not start", text or "", re.I))


def call(name, prompt, title, timeout_min=30, max_turns=60, log=None, git=False, _headless=False,
         keep_going=None, nudges=0):
    """Run one model on one prompt (it may use tools in the repo). Never raises.

    keep_going(reply_text) -> follow-up message or None. When it returns a message, the SAME thread gets it as its next
    turn (all earlier work in context), up to `nudges` times (Josh 11/29: "they seem to give up quickly")."""
    r = _call(name, prompt, title, timeout_min, max_turns, log, git, _headless)
    texts = [r.text]
    for i in range(nudges if keep_going else 0):
        msg = keep_going(r.text) if r.ok else None
        if not msg or not getattr(r, "thread", None):
            break
        if log:
            log(f"{name}: stopped early, sending follow-up {i + 1}/{nudges}")
        r2 = send(r.thread, msg, timeout_min, log, name)
        if not r2.ok:
            break
        r2.thread = r.thread
        texts.append(r2.text)
        r = r2
    if len(texts) > 1:
        r.text = "\n\n=== FOLLOW-UP ===\n\n".join(texts)
    return r


def send(thread, message, timeout_min=30, log=None, name="claude"):
    """Next turn in an existing T3 thread."""
    t0 = time.time()
    try:
        p = subprocess.run([str(T3), "thread", "send", thread, "-", "--wait", "--json"],
                           input=WORKER_NOTE + spill(message, f"followup-{name}"),
                           capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=REPO, env=env(),
                           timeout=timeout_min * 60)
        j = json.loads(p.stdout.strip().splitlines()[-1]) if p.stdout.strip() else {}
        ok = j.get("status") == "completed" and bool(j.get("reply"))
        text = j.get("reply") or j.get("error") or p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        ok, text = False, f"timed out after {timeout_min} min"
    except (OSError, ValueError, IndexError) as e:
        ok, text = False, f"send failed: {e}"
    r = Reply(name, ok, text, round(time.time() - t0, 1))
    if log:
        log(f"{name}: follow-up {'ok' if ok else 'FAILED'} in {r.seconds:.0f}s")
    return r


T3_MAX = 100_000  # T3 refuses a message over 120,000 chars (11/30: a 209 KB Lean file made every review fail in 0 s)


def spill(prompt, title):
    """A prompt too long for one T3 message goes to a file in the repo; the message tells the worker to read it."""
    if len(prompt) <= T3_MAX:
        return prompt
    d = REPO / "work" / "prompts"
    d.mkdir(parents=True, exist_ok=True)
    f = d / (re.sub(r"[^\w.-]+", "-", title)[:80] + time.strftime("-%Y%m%d-%H%M%S") + ".md")
    f.write_text(prompt, encoding="utf-8")
    rel = f.relative_to(REPO).as_posix()
    return (f"Your full task is too long for one message, so it is saved in the repo at `{rel}` "
            f"({len(prompt):,} characters). Read that whole file first (in chunks if needed) and do exactly the task it "
            f"describes, ending with the JSON it asks for.\n\nFirst part of the task:\n\n{prompt[:4000]}")


def _call(name, prompt, title, timeout_min=30, max_turns=60, log=None, git=False, _headless=False):
    spec = PANEL[name]
    t0 = time.time()
    thread = None
    if spec["kind"] == "t3" and not _headless:
        prompt = WORKER_NOTE + spill(prompt, title)
    try:
        if _headless:
            cmd = ["claude", "-p", "--model", CLAUDE_MODEL, "--max-turns", str(max_turns),
                   "--allowedTools", CLAUDE_TOOLS + (GIT_TOOLS if git else ""), "--output-format", "text"]
            p = subprocess.run(cmd, input=prompt, capture_output=True, text=True, encoding="utf-8",
                               errors="replace", cwd=REPO, env=env(), timeout=timeout_min * 60, shell=False)
            text = p.stdout.strip()
            ok = p.returncode == 0 and bool(text)
            if not ok:
                text = (text + "\n" + p.stderr.strip()).strip()
        else:
            cmd = [str(T3), "thread", "start", str(REPO), "-", "--title", f"crosscheck: {title}"[:80],
                   "--provider", spec["provider"], "--model", spec["model"], "--wait", "--json"]
            p = subprocess.run(cmd, input=prompt, capture_output=True, text=True, encoding="utf-8",
                               errors="replace", cwd=REPO, env=env(), timeout=timeout_min * 60)
            text, ok = p.stdout.strip(), False
            try:
                j = json.loads(text.splitlines()[-1]) if text else {}
                ok = j.get("status") == "completed" and bool(j.get("reply"))
                thread = j.get("threadId")
                text = j.get("reply") or j.get("error") or text
            except (ValueError, IndexError):
                text = (text + "\n" + p.stderr.strip()).strip()
            if not ok and not text.strip():  # an empty stdout used to hide T3's refusal (11/30)
                text = f"t3 exit {p.returncode}: {p.stderr.strip()[-2000:]}"
    except subprocess.TimeoutExpired:
        ok, text = False, f"timed out after {timeout_min} min"
    except OSError as e:
        ok, text = False, f"could not start: {e}"
    if not ok and name == "claude" and not _headless and t3_down(text):
        # the T3 app is closed: run the same Fable job headless instead
        if log:
            log("claude: T3 unreachable, running headless")
        return _call(name, prompt.replace(WORKER_NOTE, "", 1), title, timeout_min, max_turns, log, git, _headless=True)
    if not ok and LIMIT_RE.search(text or ""):
        set_cooldown(name, text)
    r = Reply(name, ok, text, round(time.time() - t0, 1))
    r.thread = thread
    if log:
        log(f"{name}: {'ok' if ok else 'FAILED'} in {r.seconds:.0f}s ({len(text)} chars)")
    return r


def extract_json(text):
    """Last {...} block in a reply, parsed; None when there is none."""
    end = text.rfind("}")
    while end != -1:
        depth = 0
        for i in range(end, -1, -1):
            if text[i] == "}":
                depth += 1
            elif text[i] == "{":
                depth -= 1
                if depth == 0:
                    try:
                        return json.loads(text[i:end + 1])
                    except ValueError:
                        break
        end = text.rfind("}", 0, end)
    return None
