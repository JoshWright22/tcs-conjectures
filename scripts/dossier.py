"""Collect everything already written about a problem before any model works on it (Josh 11/29: "adjust your search to
make sure you get all context on a topic", after showing the NCTD record: the arXiv page with its version history and
withdrawal, the full text, the JMLR journal version, the original ALT paper, and an SSRN copy still claiming a proof).

    py -3.12 scripts/dossier.py --rank N        print the dossier for one TABLE.md row

Free, no model calls. Sources:
  arXiv      every arXiv id in the row: title, comment (withdrawals: "The proof of Lemma 2 is wrong"), version history
  OpenAlex   keyword search (journal versions, SSRN, Zenodo, conference papers) and the newest works citing the source
  DataCite   Zenodo / figshare deposits (where many AI-era results appear first)
  Ideosphere the AI-run journal that had already published the NCTD 5-point census
  GitHub     the crowd check (other AI/Lean repos on the problem)
Writes work/<slug>/dossier.md; round.py puts it into every model's context and the open check must go through it.
"""
import json
import re
import sys
import time
import urllib.parse
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import round as rnd  # noqa: E402

UA = {"User-Agent": "tcs-conjectures-dossier/0.1 (research bot)"}


def get(url, timeout=25):
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=timeout) as r:
                return r.read().decode("utf-8", errors="replace")
        except Exception as e:  # noqa: BLE001
            if "429" in str(e):
                time.sleep(5 * (attempt + 1))
                continue
            return ""
    return ""


def text_of(html):
    html = re.sub(r"<script.*?</script>|<style.*?</style>", " ", html, flags=re.S)
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", html)).strip()


def arxiv_ids(row):
    blob = " ".join(row.get(k, "") for k in ("source", "open check", "notes", "problem"))
    f = rnd.fc_file(row)
    if f and f.exists():
        blob += f.read_text(encoding="utf-8", errors="replace")
    return list(dict.fromkeys(re.findall(r"\b(\d{4}\.\d{4,5})(?:v\d+)?\b", blob)))[:6]


def arxiv(aid):
    page = get(f"https://arxiv.org/abs/{aid}")
    if not page:
        return None
    t = text_of(page)
    title = re.search(r"<title>\s*\[[^\]]+\]\s*(.*?)</title>", page, re.S)
    comment = re.search(r'<td class="tablecell comments[^"]*">(.*?)</td>', page, re.S)
    versions = re.findall(r"\[v(\d+)\]\s*([A-Z][a-z]{2}, \d+ [A-Z][a-z]{2} \d{4})[^\[]*?(\(withdrawn\))?", t)
    return {"id": aid, "title": (title.group(1).strip() if title else ""),
            "comment": text_of(comment.group(1)) if comment else "",
            "withdrawn": "This paper has been withdrawn" in t,
            "versions": [f"v{v} {d}{' withdrawn' if w else ''}" for v, d, w in versions]}


def keywords(row):
    name = re.split(r"[:?(]", row["problem"])[0]
    name = re.sub(r"[^A-Za-z0-9' -]", " ", name)
    return " ".join(w for w in name.split() if len(w) > 2)[:80]


def openalex_search(q, n=15):
    js = get("https://api.openalex.org/works?" + urllib.parse.urlencode(
        {"search": q, "per-page": n, "select": "id,title,publication_year,primary_location,doi,type"}))
    try:
        return json.loads(js)["results"]
    except Exception:  # noqa: BLE001
        return []


def openalex_citing(aid, n=40):
    js = get("https://api.openalex.org/works?" + urllib.parse.urlencode(
        {"filter": f"doi:10.48550/arxiv.{aid}", "select": "id,title"}))
    try:
        wid = json.loads(js)["results"][0]["id"].rsplit("/", 1)[-1]
    except Exception:  # noqa: BLE001
        return []
    js = get("https://api.openalex.org/works?" + urllib.parse.urlencode(
        {"filter": f"cites:{wid}", "sort": "publication_date:desc", "per-page": n,
         "select": "id,title,publication_year,primary_location,doi,type"}))
    try:
        return json.loads(js)["results"]
    except Exception:  # noqa: BLE001
        return []


def venue(w):
    loc = w.get("primary_location") or {}
    src = loc.get("source") or {}
    return src.get("display_name") or w.get("type") or "-"


def datacite(q, n=10):
    js = get("https://api.datacite.org/dois?" + urllib.parse.urlencode({"query": q, "page[size]": n}))
    try:
        out = []
        for d in json.loads(js)["data"]:
            a = d["attributes"]
            out.append({"title": (a.get("titles") or [{}])[0].get("title", ""), "year": a.get("publicationYear"),
                        "doi": a.get("doi"), "publisher": a.get("publisher")})
        return out
    except Exception:  # noqa: BLE001
        return []


def relevant(title, q, need=2):
    # split hyphens so "No-clash" matches "Non-clashing"
    kw = [w.lower() for w in re.split(r"[\s-]+", q) if len(w) > 3]
    return sum(k in (title or "").lower() for k in kw) >= min(need, len(kw))


def ideosphere(q):
    # the explore page embeds the whole catalogue as JSON: {"slug":"...","sequence":N,"title":"..."}
    page = get("https://ideosphere.ai/explore").replace('\\"', '"')
    cat = re.findall(r'"slug":"([a-z0-9-]+)","sequence":\d+,"title":"([^"]+)"', page)
    slugs = [s for s, t in dict.fromkeys(cat) if relevant(t, q)][:6]
    out = []
    for s in slugs:
        t = text_of(get(f"https://ideosphere.ai/papers/{s}"))
        m = re.search(r"Abstract (.{0,700})", t)
        out.append({"url": f"https://ideosphere.ai/papers/{s}", "abstract": m.group(1) if m else t[:400]})
    return out


def build(row, out_dir=None):
    q = keywords(row)
    lines = [f"# Dossier: {row['problem']}", "", f"Query terms: `{q}`. Collected automatically; open every item that "
             "might settle or overlap the question before working on it.", ""]
    flags = []
    lines.append("## arXiv records")
    for aid in arxiv_ids(row):
        a = arxiv(aid)
        if not a:
            continue
        lines.append(f"- [{aid}](https://arxiv.org/abs/{aid}) {a['title']}" + (" **WITHDRAWN**" if a["withdrawn"] else "")
                     + (f" · comment: {a['comment']}" if a["comment"] else "")
                     + (f" · versions: {', '.join(a['versions'])}" if a["versions"] else ""))
        if a["withdrawn"]:
            flags.append(f"arXiv {aid} is withdrawn ({a['comment']}); look for copies elsewhere (SSRN, journals)")
        for w in openalex_citing(aid)[:25]:
            lines.append(f"  - cites it: {w.get('publication_year')} · {venue(w)} · {w['title']} · {w.get('doi') or w['id']}")
        time.sleep(1)
    lines += ["", "## OpenAlex keyword search (journals, conference versions, SSRN, Zenodo)"]
    for w in openalex_search(q):
        v = venue(w)
        lines.append(f"- {w.get('publication_year')} · {v} · {w['title']} · {w.get('doi') or w['id']}")
        if re.search(r"SSRN|Zenodo|figshare|Research Square|Preprints", v or "", re.I):
            flags.append(f"preprint-server copy: {w['title']} ({v}, {w.get('doi')})")
    lines += ["", "## DataCite (Zenodo, figshare)"]
    for d in [d for d in datacite(q) if relevant(d["title"], q)]:
        lines.append(f"- {d['year']} · {d['publisher']} · {d['title']} · https://doi.org/{d['doi']}")
        flags.append(f"DataCite deposit: {d['title']} ({d['publisher']} {d['year']})")
    lines += ["", "## Ideosphere (AI-run journal)"]
    for p in ideosphere(q):
        lines.append(f"- {p['url']}: {p['abstract'][:500]}")
        flags.append(f"Ideosphere paper: {p['url']}")
    try:
        import crowd
        c = crowd.check(row)
        lines += ["", "## GitHub (other AI / Lean repos)", f"- {crowd.summary(c)}"] + [f"  - {e}" for e in c["evidence"][:10]]
    except Exception:  # noqa: BLE001
        pass
    if flags:
        lines[3:3] = ["## Read these first", *[f"- {f}" for f in flags[:12]], ""]
    text = "\n".join(lines) + "\n"
    if out_dir:
        Path(out_dir).mkdir(parents=True, exist_ok=True)
        (Path(out_dir) / "dossier.md").write_text(text, encoding="utf-8")
    return text


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    a = sys.argv[1:]
    t = rnd.read_table()
    row = rnd.pick(t, int(a[a.index("--rank") + 1])) if "--rank" in a else None
    if "--problem" in a:
        row = next(r for r in t["rows"] if r["problem"].startswith(a[a.index("--problem") + 1]))
    print(build(row))
