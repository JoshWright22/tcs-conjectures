"""Is anyone else already working on this problem? (Josh 11/29: "make sure we arent wasting compute on things others
are regularlly tackling".) Free: GitHub search only, no model calls.

    py -3.12 scripts/crowd.py --rank N        check one TABLE.md row
    py -3.12 scripts/crowd.py --sweep         check every queued row and mark crowded ones `skip (others on it)`

Searches GitHub code, pull requests and issues for the formal-conjectures declaration names, the module name, the
arXiv ids and the problem's name, excluding this repo. Counts distinct other repositories with activity in the last
90 days, plus any pull request to google-deepmind/formal-conjectures that targets the same file. 11/29 found WOWII 84
in open-math-agents, SolveEveryProblem, conjectures-lean, The-Last-Math-Competition and a formal-conjectures PR.
"""
import datetime as dt
import json
import re
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import round as rnd  # noqa: E402

OURS = "JoshWright22/tcs-conjectures"
UPSTREAM = "google-deepmind/formal-conjectures"
DAYS = 90
CROWDED_REPOS = 2  # this many other repos with recent hits = someone is on it


def gh(args):
    for attempt in range(3):
        p = subprocess.run(["gh", *args], capture_output=True, text=True, encoding="utf-8", errors="replace")
        if p.returncode == 0:
            try:
                return json.loads(p.stdout or "[]")
            except ValueError:
                return []
        if "rate limit" in (p.stderr or "").lower():
            time.sleep(30 * (attempt + 1))
            continue
        return []
    return []


def terms(row):
    out = []
    f = rnd.fc_file(row)
    if f and f.exists():
        text = f.read_text(encoding="utf-8", errors="replace")
        # only distinctive names: `conjecture_2`, `erdos_10`-style short names and bare file numbers (203, 3, 135508)
        # matched ClickHouse, WebKit and thousands of unrelated repos in the 11/29 sweep
        names = re.findall(r"@\[category research open[^\]]*\]\s*theorem\s+([^\s:({\[]+)", text)[:3]
        out += [n for n in names if len(n) >= 10 and not re.fullmatch(r"(conjecture|variants|problem)[\w.]*", n, re.I)]
        if not f.stem.isdigit() and len(f.stem) >= 8:
            out.append(f.stem)
        folder = f.parent.name
        if folder == "OEIS" and f.stem.isdigit():
            out.append("A" + f.stem.zfill(6))  # the OEIS id itself
        elif folder == "ErdosProblems" and f.stem.isdigit():
            out.append(f"erdos_{f.stem}")
    blob = " ".join([row.get("source", ""), row.get("open check", ""), row.get("notes", "")])
    out += sorted(set(re.findall(r"\b(\d{4}\.\d{4,5})\b", blob)))[:3]
    import unicodedata
    name = re.split(r"[:?(]", row["problem"])[0]
    name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()  # Erdős -> Erdos
    name = re.sub(r"[^A-Za-z0-9' -]", " ", name)
    words = [w for w in name.split() if len(w) > 2][:6]
    alpha = [w for w in words if not w.isdigit() and len(w) > 3]
    if len(words) >= 2 and len(alpha) >= 2:  # "Erdos 203" alone matches every repo with a 203 in it
        out.append('"' + " ".join(words) + '"')
    seen, uniq = set(), []
    for t in out:
        if t and t.lower() not in seen and t not in ("conjecture", "variants"):
            seen.add(t.lower())
            uniq.append(t)
    return uniq


WORKY = re.compile(r"(\.lean$|proof|conjecture|atlas|sweep|attempt|formal|open.?problem)", re.I)  # not homework folders


def keywords(row):
    name = re.sub(r"[^A-Za-z0-9 ]", " ", re.split(r"[:?(]", row["problem"])[0])
    return [w.lower() for w in name.split() if len(w) > 4 and w.lower() not in ("conjecture", "problem", "always")]


def check(row):
    since = (dt.date.today() - dt.timedelta(days=DAYS)).isoformat()
    repos, evidence, upstream_prs = set(), [], []
    kw = keywords(row)
    for t in terms(row):
        generic = bool(re.fullmatch(r"\d{4}\.\d{4,5}", t))  # an arXiv id is cited by every paper-list repo
        q = t if t.startswith("\"") else f"\"{t}\""  # exact: GitHub splits Finite.Equation677_... into Finite, ...
        for r in gh(["search", "code", q, "--limit", "30", "--json", "repository,path"]):
            repo, path = r["repository"]["nameWithOwner"], r["path"]
            if repo in (OURS, UPSTREAM) or not WORKY.search(path):
                continue
            if generic and not path.endswith(".lean") and not any(k in path.lower() for k in kw):
                continue
            repos.add(repo)
            evidence.append(f"code {repo}/{path}")
        time.sleep(7)  # code search: 10 requests a minute
        for kind in ("prs", "issues"):
            for r in gh(["search", kind, q, "--limit", "30", "--updated", f">={since}",
                         "--json", "repository,title,state,updatedAt,url"]):
                repo = r["repository"]["nameWithOwner"]
                if repo == OURS:
                    continue
                title = r["title"].lower()
                if t.strip("\"").lower() not in title and not (sum(k in title for k in kw) >= min(2, len(kw)) and kw):
                    continue
                if repo == UPSTREAM:
                    if kind == "prs":
                        if re.search(r"prove|proof|solv|disprov|counterexample|partial|resolv|settle", title):  # not statement fixes
                            upstream_prs.append(f"{r['state']} {r['url']} {r['title'][:80]}")
                    continue
                repos.add(repo)
                evidence.append(f"{kind[:-1]} {r['url']} ({r['state']}, {r['updatedAt'][:10]})")
            time.sleep(2)
        if t.startswith("\""):
            # whole repositories named after the problem (11/30: two Lean repos on the 1/3-2/3 conjecture had no
            # matching code path, PR or issue and were only visible in a repository search)
            for r in gh(["search", "repos", q, "--limit", "30", "--updated", f">={since}",
                         "--json", "fullName,description,updatedAt"]):
                repo = r["fullName"]
                text = (repo + " " + (r.get("description") or "")).lower()
                if repo in (OURS, UPSTREAM) or not re.search(r"lean|proof|conjecture|formal|attempt|open.?problem", text):
                    continue
                repos.add(repo)
                evidence.append(f"repo {repo} ({r['updatedAt'][:10]})")
            time.sleep(2)
    crowded =len(repos) >= CROWDED_REPOS or bool(upstream_prs)
    return {"crowded": crowded, "repos": sorted(repos), "upstream_prs": upstream_prs[:5],
            "evidence": evidence[:12], "terms": terms(row)}


def summary(c):
    bits = []
    if c["repos"]:
        bits.append(f"{len(c['repos'])} other repos: " + ", ".join(c["repos"][:5]))
    if c["upstream_prs"]:
        bits.append("formal-conjectures PR: " + c["upstream_prs"][0])
    return "; ".join(bits) or "no other activity found"


def sweep():
    t = rnd.read_table()
    queued = [r for r in t["rows"] if r["status"].startswith(("queued", "failed"))]
    marked = []
    log = rnd.STATE / "crowd.jsonl"
    for row in queued:
        c = check(row)
        with open(log, "a", encoding="utf-8") as f:
            f.write(json.dumps({"when": dt.datetime.now().isoformat(timespec="minutes"), "problem": row["problem"], **c},
                               ensure_ascii=False) + "\n")
        print(("CROWDED " if c["crowded"] else "clear   ") + row["problem"][:70] + " :: " + summary(c), flush=True)
        if c["crowded"]:
            marked.append((row["problem"], summary(c)))
    if marked:
        with rnd.Lock():
            for prob, why in marked:
                rnd.update_row(prob, status="skip (others on it)", notes=f"crowd check {dt.date.today()}: {why}"[:300])
            rnd.add_history(f"- {dt.date.today().isoformat()} Crowd sweep: {len(marked)} queued problems skipped because "
                            "other AI efforts are already working on them (GitHub search; details in crowd.jsonl)")
            R = type("R", (), {"slug": "crowd", "lean_path": rnd.REPO / "x", "push": True, "log": staticmethod(print)})()
            rnd.commit(R, f"Crowd sweep: skip {len(marked)} problems others are working on")
    print(f"{len(marked)} of {len(queued)} queued rows are crowded")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    if "--sweep" in a:
        sweep()
    elif "--rank" in a:
        row = rnd.pick(rnd.read_table(), int(a[a.index("--rank") + 1]))
        c = check(row)
        print(json.dumps(c, indent=1, ensure_ascii=False))
