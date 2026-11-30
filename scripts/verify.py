"""Check one result file the way the README promises.

    py -3.12 scripts/verify.py LeanConjectures/Foo.lean [--json]

A result file marks each claim with a comment line right above the theorem:
    -- CLAIM: full <fc.decl.name>        proves the formal-conjectures statement exactly
    -- CLAIM: negation <fc.decl.name>    proves its negation (a counterexample / disproof)
    -- CLAIM: partial                    a special case or weaker statement (reviewed by a model, not matched)
Checks: the file compiles in the lake env, no sorry / admit / new axioms, `#print axioms` of every claimed theorem
shows only propext, Classical.choice, Quot.sound, and every full/negation claim is kernel-checked against the
formal-conjectures declaration with LeanConjectures.Check. Exit 0 only when everything passes.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
import shutil  # noqa: E402
_win = Path.home() / ".elan" / "bin" / "lake.exe"
LAKE = str(_win) if _win.exists() else (shutil.which("lake") or "lake")  # Windows box or CI runner
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BAD_TOKENS = [r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b", r"\bnative_decide\b", r"implemented_by", r"@\[extern"]


def lake_env():
    e = dict(os.environ)
    elan = str(Path.home() / ".elan" / "bin")
    e["PATH"] = elan + os.pathsep + e.get("PATH", "")
    return e


def run_lean(path, timeout=3600):
    p = subprocess.run([LAKE, "env", "lean", str(path)], cwd=REPO, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=lake_env(), timeout=timeout)
    return p.returncode, (p.stdout + p.stderr)


def module_of(path):
    rel = Path(path).resolve().relative_to(REPO).with_suffix("")
    return ".".join(rel.parts)


def claims(text):
    """[(kind, fc_name_or_None, our_theorem_name)] from CLAIM comments."""
    out = []
    lines = text.splitlines()
    ns = []
    for i, line in enumerate(lines):
        m = re.match(r"\s*namespace\s+(\S+)", line)
        if m:
            ns.append(m.group(1))
        if re.match(r"\s*end\s+" + re.escape(ns[-1]) + r"\s*$", line) if ns else False:
            ns.pop()
        m = re.match(r"\s*--\s*CLAIM:\s*(full|negation|partial|ours)\s*(\S+)?", line)
        if not m:
            continue
        for j in range(i + 1, min(i + 15, len(lines))):
            t = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([^\s:({\[]+)", lines[j])
            if t:
                name = t.group(1)
                full = ".".join(ns + [name]) if ns else name
                out.append((m.group(1), m.group(2), full))
                break
    return out


def verify(path):
    path = Path(path)
    if not path.is_absolute():
        path = (REPO / path).resolve()
    report = {"file": str(path.relative_to(REPO)).replace("\\", "/"), "checks": [], "ok": False, "claims": []}

    def check(name, ok, detail=""):
        report["checks"].append({"check": name, "ok": bool(ok), "detail": detail[-1500:]})
        return ok

    text = path.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    bad = [t for t in BAD_TOKENS if re.search(t, code, flags=re.M)]
    check("no sorry/admit/axiom/native_decide", not bad, ", ".join(bad))
    cl = claims(text)
    report["claims"] = [{"kind": k, "fc": f, "theorem": n} for k, f, n in cl]
    check("has at least one CLAIM", bool(cl), "add a '-- CLAIM: full|negation|partial|ours' line above each result")
    own_defs = not re.search(r"^\s*(?:public\s+)?import\s+FormalConjectures", text, flags=re.M)
    if own_defs and any(k in ("ours", "partial") for k, _, _ in cl):
        # our own statement: definitions must be pinned by tests (Fable research 11/29: a Lean statement can
        # type-check while changing the meaning; model review alone catches about 92%)
        n_ex = len(re.findall(r"^\s*example\b", code, flags=re.M))
        check("at least 3 `example` sanity tests for our own definitions", n_ex >= 3, f"found {n_ex}")

    mod = module_of(path)
    # lake build compiles the file and whatever formal-conjectures modules it imports
    b = subprocess.run([LAKE, "build", mod, "LeanConjectures.Check"], cwd=REPO, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=lake_env(), timeout=3600)
    out = b.stdout + b.stderr
    rc = 0 if b.returncode == 0 and not re.search(r"\berror:", out) else 1
    check("compiles (lake build)", rc == 0, out)

    if cl and rc == 0:
        fc_imports = sorted(set(re.findall(r"^\s*(?:public\s+)?import\s+(FormalConjectures\S*)", text, flags=re.M)))
        lines = ["import LeanConjectures.Check", f"import {mod}"] + [f"import {m}" for m in fc_imports]
        for kind, fc, ours in cl:
            lines.append(f"#print axioms {ours}")
            if kind == "full":
                lines.append(f"#same_statement {ours} {fc}")
            elif kind == "negation":
                lines.append(f"#negated_statement {ours} {fc}")
        chk = REPO / ".lake" / "verify_check.lean"
        chk.parent.mkdir(exist_ok=True)
        chk.write_text("\n".join(lines) + "\n", encoding="utf-8")
        if True:
            rc2, out2 = run_lean(chk)
            axioms = set()
            for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", out2):
                axioms |= {a.strip() for a in m.group(1).split(",") if a.strip()}
            check("axioms only propext/Classical.choice/Quot.sound", rc2 == 0 and axioms <= OK_AXIOMS,
                  f"axioms: {sorted(axioms)}\n{out2}")
            for kind, fc, ours in cl:
                if kind in ("full", "negation"):
                    tag = "STATEMENT MATCH" if kind == "full" else "NEGATION MATCH"
                    check(f"{ours} matches {fc} ({kind})", f"{tag}: {ours}" in out2, out2)
    report["ok"] = all(c["ok"] for c in report["checks"])
    return report


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    r = verify(sys.argv[1])
    if "--json" in sys.argv:
        print(json.dumps(r, indent=1, ensure_ascii=False))
    else:
        for c in r["checks"]:
            print(("PASS " if c["ok"] else "FAIL ") + c["check"] + ("" if c["ok"] else f"\n    {c['detail'][-600:]}"))
        print("VERIFIED" if r["ok"] else "NOT VERIFIED")
    sys.exit(0 if r["ok"] else 1)
