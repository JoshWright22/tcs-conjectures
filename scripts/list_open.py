"""List open problems in formal-conjectures: one line per `@[category research open ...]` theorem.

    py -3.12 scripts/list_open.py [folder ...] [--json]

Prints file, theorem name and the first line of its docstring. Used to pick TABLE.md candidates.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / "ref" / "formal-conjectures" / "FormalConjectures"
PAT = re.compile(r"/--(?P<doc>(?:(?!-/).)*?)-/\s*@\[category research open[^\]]*\]\s*theorem\s+(?P<name>[^\s:({\[]+)", re.S)


def scan(folders):
    out = []
    for folder in folders:
        for f in sorted((ROOT / folder).rglob("*.lean")):
            text = f.read_text(encoding="utf-8", errors="replace")
            for m in PAT.finditer(text):
                doc = " ".join(m.group("doc").split())
                out.append({"file": str(f.relative_to(ROOT.parent)).replace("\\", "/"), "name": m.group("name"), "doc": doc})
    return out


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    rows = scan(args or ["WrittenOnTheWallII", "OEIS", "Arxiv", "Paper", "Mathoverflow", "Kourovka", "Other", "Books"])
    if "--json" in sys.argv:
        print(json.dumps(rows, indent=1, ensure_ascii=False))
    else:
        for r in rows:
            print(f"{r['file']} :: {r['name']} :: {r['doc'][:220]}")
