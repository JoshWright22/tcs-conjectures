"""Rebuild the README results table and the searchable site (docs/index.html, served by GitHub Pages) from TABLE.md.

    py -3.12 scripts/site_gen.py
"""
import json
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
ICON = {"verified": "✅", "counterexample": "✅", "partial": "🟡", "not verified": "⬜"}


def rows():
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import round as rnd  # noqa: E402  (shares the TABLE.md parser)
    return rnd.read_table()["rows"]


def status_of(r):
    s = r["status"]
    for k in ("verified", "counterexample", "partial", "not verified"):
        if s.startswith(k):
            return k
    return None


def minor_results():
    """Stepping stones under results/minor/ (Josh 11/30: "im only looking for important results"): Lean-verified but
    below the importance bar, so never in the README Results table or the headline counts. [(title, folder, lean)]"""
    out = []
    for d in sorted((REPO / "results" / "minor").glob("*/")):
        readme = d / "README.md"
        if not readme.exists():
            continue
        title = readme.read_text(encoding="utf-8").splitlines()[0].lstrip("# ").strip()
        lean = sorted(d.glob("*.lean"))
        out.append((title, f"results/minor/{d.name}/", lean[0].name if lean else None))
    return out


def readme_table(rs):
    res = [r for r in rs if status_of(r)]
    if not res:
        return "No results yet. The loop is working through [TABLE.md](TABLE.md).\n"
    cells = []
    for i, r in enumerate(res, 1):
        link = re.search(r"\(results/([^)]+)\)", r["notes"])
        name = f"[{r['problem']}](results/{link.group(1)})" if link else r["problem"]
        cells.append((f"**{i}.** {name}", ICON[status_of(r)]))
    half = (len(cells) + 1) // 2  # two columns side by side, like a catalogue
    out = ["| Problem | Lean | Problem | Lean |", "| :--- | :---: | :--- | :---: |"]
    for a, b in zip(cells[:half], cells[half:] + [("", "")]):
        out.append(f"| {a[0]} | {a[1]} | {b[0]} | {b[1]} |")
    return "\n".join(out) + "\n"


def progress(rs):
    """Josh 11/29: "update readme regularly so I can look at progress"."""
    import datetime as dt
    hist = (REPO / "HISTORY.md").read_text(encoding="utf-8") if (REPO / "HISTORY.md").exists() else ""
    events = [l for l in hist.splitlines() if l.startswith("- ")]
    count = lambda *ks: sum(1 for r in rs if r["status"].startswith(ks))  # noqa: E731
    working = [r["problem"] for r in rs if r["status"].startswith("working")]
    out = [f"*Updated {dt.datetime.now():%Y-%m-%d %H:%M} (Arizona time) by the loop.*", "",
           f"- **Results:** {count('verified', 'counterexample')} verified or counterexample, {count('partial')} partial",
           f"- **Not counted:** {len(minor_results())} [minor stepping stones](CONTENTS.md#minor-results-and-stepping-stones-not-published) "
           f"(Lean-verified, below the importance bar), {count('prior work found')} where prior work turned up, "
           f"{count('skip (already')} already solved before we started, {count('skip (others')} others are working on, "
           f"{count('skip (minor')} skipped as too minor to be worth compute, {count('failed', 'parked')} attempts without "
           "a verified result",
           f"- **Queue:** {count('queued')} problems waiting, {count('needs review')} awaiting an independent review",
           f"- **Working on now:** {'; '.join(working) if working else 'nothing at this moment'}",
           "", "Latest rounds (newest first; full list in [HISTORY.md](HISTORY.md)):", ""]
    out += events[:8] or ["- none yet"]
    return "\n".join(out) + "\n"


def link_of(r):
    m = re.search(r"\(results/([^)]+?)/?\)", r["notes"])
    return f"results/{m.group(1)}/" if m else None


def catalogue(rs):
    """CONTENTS.md, docs/lean-status.md, docs/verification.md (the reference repo's catalogue pages)."""
    res = [r for r in rs if status_of(r)]
    prior = [r for r in rs if r["status"].startswith("prior work found")]
    lines = ["# Contents", "", "Every problem this repository has worked on, with what was found. Generated from "
             "[TABLE.md](TABLE.md) after each round.", "", "## Results", ""]
    lines += [f"- [{r['problem']}]({link_of(r) or 'TABLE.md'}) · {r['field']} · **{status_of(r)}** · {r['source']}"
              for r in res] or ["- none yet"]
    lines += ["", "## Minor results and stepping stones (not published)", "",
              "Lean-verified, but judged below the importance bar (a fresh judge scores each result 1-10; 7 is the bar) (Josh: \"im only looking "
              "for important results\"). Kept as evidence toward the general problem, which stays open in the queue.", ""]
    lines += [f"- [{t}]({link})" for t, link, _ in minor_results()] or ["- none"]
    lines += ["", "## Prior work found (not counted as new results)", ""]
    lines += [f"- [{r['problem']}]({link_of(r) or 'TABLE.md'}) · {r['notes'][:220]}" for r in prior] or ["- none"]
    lines += ["", "## Skipped before any proof work", ""]
    lines += [f"- {r['problem']} · {r['status']} · {r['notes'][:160]}" for r in rs
              if r["status"].startswith(("skip", "parked"))] or ["- none"]
    (REPO / "CONTENTS.md").write_text("\n".join(lines) + "\n", encoding="utf-8")

    docs = REPO / "docs"
    ls = ["# Lean status", "", "For each result: the Lean file, what kind of claim it makes, and how its statement was "
          "checked. `full`/`negation` claims are kernel-matched against google-deepmind/formal-conjectures (pinned "
          "`d0fda09`); `ours`/`partial` claims carry definition sanity tests and two independent statement reviews.", "",
          "| Problem | Lean file | Status | Statement check |", "| :--- | :--- | :--- | :--- |"]
    vf = ["# Verification", "", "Set up once: install [elan](https://github.com/leanprover/elan), then from the "
          "repository root run `lake exe cache get` (downloads the Mathlib build; never builds Mathlib from source).",
          "", "Each result is checked by one command, which builds it, rejects `sorry`/`admit`/new axioms/`native_decide`, "
          "prints the axioms, and kernel-checks the statement where formal-conjectures states it:", ""]
    for r in res + prior:
        link = link_of(r)
        if not link:
            continue
        lean = sorted((REPO / link).glob("*.lean"))
        if not lean:
            continue
        f = lean[0].name
        kind = "formal-conjectures kernel match" if r["Lean statement"].startswith("FC") else "our statement, reviewed"
        ls.append(f"| [{r['problem']}](../{link}) | [`{f}`](../{link}{f}) | {r['status']} | {kind} |")
        vf += [f"## {r['problem']}", "", "```sh", f"py -3.12 scripts/verify.py LeanConjectures/{f}", "```",
               f"Records: [proof](../{link}PROOF.md) · [reviews](../{link}REVIEW.md) · [prior-art audit](../{link}PRIOR_AUDIT.md)", ""]
    (docs / "lean-status.md").write_text("\n".join(ls) + "\n", encoding="utf-8")
    (docs / "verification.md").write_text("\n".join(vf) + "\n", encoding="utf-8")


def build():
    rs = rows()
    (REPO / "docs").mkdir(exist_ok=True)
    catalogue(rs)
    readme = REPO / "README.md"
    text = readme.read_text(encoding="utf-8-sig")
    block = "<!-- RESULTS START -->\n" + readme_table(rs) + "<!-- RESULTS END -->"
    if "<!-- RESULTS START -->" in text:
        text = re.sub(r"<!-- RESULTS START -->.*?<!-- RESULTS END -->", lambda _: block, text, flags=re.S)
    else:
        text = text.rstrip() + "\n\n## Results\n\n" + block + "\n"
    pblock = "<!-- PROGRESS START -->\n" + progress(rs) + "<!-- PROGRESS END -->"
    if "<!-- PROGRESS START -->" in text:
        text = re.sub(r"<!-- PROGRESS START -->.*?<!-- PROGRESS END -->", lambda _: pblock, text, flags=re.S)
    else:
        text = text.replace("## Verification", "## Progress\n\n" + pblock + "\n\n## Verification", 1)
    readme.write_text(text, encoding="utf-8")

    data = [{"rank": r["rank"], "problem": r["problem"], "source": r["source"], "field": r["field"],
             "lean": r["Lean statement"], "chance": r["chance"], "status": r["status"],
             "models": r["models tried"], "notes": r["notes"], "kind": status_of(r) or "open"} for r in rs]
    docs = REPO / "docs"
    docs.mkdir(exist_ok=True)
    (docs / ".nojekyll").write_text("", encoding="utf-8")
    (docs / "index.html").write_text(PAGE.replace("__DATA__", json.dumps(data, ensure_ascii=False).replace("</", "<\\/")),
                                     encoding="utf-8")


PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>TCS conjectures</title>
<meta name="description" content="New results on open problems in theoretical computer science and AI theory, cross-checked by several AI models and verified in Lean 4.">
<style>
:root{--bg:#fbfaf7;--fg:#1d1d1b;--mute:#6b6a65;--line:#e4e1d8;--card:#fff;--ok:#1f7a4d;--part:#a66b00;--open:#5a5a5a;--accent:#2b4c9a}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]){--bg:#141413;--fg:#ecebe6;--mute:#a09e96;--line:#2c2b28;--card:#1c1c1a;--ok:#5cc28d;--part:#e0a43a;--open:#a0a0a0;--accent:#8fb0ff}}
:root[data-theme="dark"]{--bg:#141413;--fg:#ecebe6;--mute:#a09e96;--line:#2c2b28;--card:#1c1c1a;--ok:#5cc28d;--part:#e0a43a;--open:#a0a0a0;--accent:#8fb0ff}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.5 Georgia,'Iowan Old Style',serif}
main{max-width:980px;margin:0 auto;padding:32px 16px 64px}h1{font-size:2rem;margin:0 0 4px;letter-spacing:-.01em}
p.lede{color:var(--mute);margin:0 0 24px;max-width:46em}a{color:var(--accent)}
.bar{display:flex;gap:8px;flex-wrap:wrap;margin-bottom:16px}input,select{font:inherit;padding:8px 10px;border:1px solid var(--line);background:var(--card);color:var(--fg);border-radius:6px}
input{flex:1;min-width:200px}.row{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:12px 14px;margin-bottom:8px}
.top{display:flex;justify-content:space-between;gap:12px;align-items:baseline}.name{font-weight:600}.tag{font:13px/1.4 ui-monospace,Consolas,monospace;white-space:nowrap}
.verified,.counterexample{color:var(--ok)}.partial{color:var(--part)}.open{color:var(--open)}.meta{color:var(--mute);font-size:14px;margin-top:4px;overflow-wrap:anywhere}
.count{color:var(--mute);font-size:14px;margin-bottom:8px}
</style></head><body><main>
<h1>TCS conjectures</h1>
<p class="lede">New results on open problems in theoretical computer science and AI theory. Each problem is attacked by several AI models (Claude, GPT, Gemini) that check each other's work, and results are verified in Lean 4 where possible. Labels are strict: <b>verified</b> means Lean checked the exact formal statement. <a href="https://github.com/JoshWright22/tcs-conjectures">Repository</a> · <a href="https://github.com/JoshWright22/tcs-conjectures/blob/main/HISTORY.md">History</a></p>
<div class="bar"><input id="q" placeholder="Search problems, fields, sources" aria-label="Search">
<select id="k" aria-label="Status"><option value="">All</option><option value="result">Results</option><option value="open">Open / queued</option></select></div>
<div class="count" id="n"></div><div id="list"></div>
<p class="meta">Curated by Josh Wright with Claude Fable 5.2, Claude Opus 5.5, GPT-6.2 and Gemini 4.</p>
</main><script>
const D=__DATA__;const q=document.getElementById('q'),k=document.getElementById('k'),L=document.getElementById('list'),N=document.getElementById('n');
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const md=s=>esc(s).replace(/\[([^\]]+)\]\(([^)]+)\)/g,(m,t,u)=>'<a href="'+(u.startsWith('http')?u:'https://github.com/JoshWright22/tcs-conjectures/tree/main/'+u)+'">'+t+'</a>');
function draw(){const t=q.value.toLowerCase(),f=k.value;const rs=D.filter(r=>(!t||JSON.stringify(r).toLowerCase().includes(t))&&(!f||(f==='open'?r.kind==='open':r.kind!=='open')));
N.textContent=rs.length+' of '+D.length+' problems';
L.innerHTML=rs.map(r=>'<div class="row"><div class="top"><span class="name">'+esc(r.problem)+'</span><span class="tag '+r.kind+'">'+esc(r.status)+'</span></div><div class="meta">'+esc(r.field)+' · '+esc(r.source)+' · chance '+esc(r.chance)+(r.models?' · tried by '+esc(r.models):'')+'</div>'+(r.notes?'<div class="meta">'+md(r.notes)+'</div>':'')+'</div>').join('');}
q.oninput=draw;k.onchange=draw;draw();
</script></body></html>
"""

if __name__ == "__main__":
    if "--commit" in sys.argv:
        # the loop's hourly progress update: rebuild under the repo lock and push only if something changed
        import subprocess
        import round as rnd  # noqa: E402
        with rnd.Lock():
            build()
            if subprocess.run(["git", "diff", "--quiet", "--", "README.md", "docs", "CONTENTS.md"], cwd=REPO).returncode:
                subprocess.run(["git", "add", "--", "README.md", "docs", "CONTENTS.md"], cwd=REPO)
                subprocess.run(["git", "commit", "-q", "-m", "Progress update"], cwd=REPO)
                subprocess.run(["git", "push", "-q", "origin", "HEAD"], cwd=REPO)
                print("progress pushed")
            else:
                print("no change")
    else:
        build()
        print("README.md and docs/index.html rebuilt")
