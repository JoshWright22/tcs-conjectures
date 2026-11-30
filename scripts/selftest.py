"""Quick self-test of the loop's pure-Python parts (no models, no Lean): py -3.12 scripts/selftest.py"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fixer  # noqa: E402
import models  # noqa: E402
import round as rnd  # noqa: E402
import verify  # noqa: E402

ok = True


def check(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)


check("fixer: our traceback is a crash",
      fixer.classify('Traceback (most recent call last):\n  File "C:\\x\\scripts\\round.py", line 5\nNameError') == "crash")
check("fixer: firefighter fault", fixer.classify("◆ job: failed because the guard is not answering") == "firefighter")
check("fixer: a finished round needs no fix", fixer.classify('ROUND RESULT {"result": "failed"}') == "none")
check("fixer: empty output is a firefighter fault", fixer.classify("") == "firefighter")
check("models: json from a reply", models.extract_json('blah {"a": {"b": 1}} end') == {"a": {"b": 1}})
check("models: no json", models.extract_json("no braces") is None)
t = rnd.read_table()
check("table: parses rows with empty cells", all(len(r) == len(t["cols"]) for r in t["rows"]) and len(t["rows"]) > 0)
check("table: slug/module", rnd.module_of(rnd.slug_of({"problem": "WOWII Conj. 84: x"})) == "WowiiConj84")
src = "namespace A\n-- CLAIM: full B.c\ntheorem t : True := trivial\n-- CLAIM: ours\nlemma u : True := trivial\nend A\n"
check("verify: claims with namespace", verify.claims(src) == [("full", "B.c", "A.t"), ("ours", None, "A.u")])
check("importance gate: 7 publishes, 6.9 does not",
      rnd.important(7) and rnd.important("8") and not rnd.important(6.9) and rnd.IMPORTANT_MIN == 7)
check("importance gate: missing score never publishes", not rnd.important(None) and not rnd.important("n/a"))
check("minor count from status", rnd.minors({"status": "queued (1 minor result kept)"}) == 1
      and rnd.minors({"status": "queued"}) == 0)
check("minor rows are still queued for pick()", rnd.pick({"rows": [{"status": "queued (1 minor result kept)",
      "rank": "1", "notes": ""}]}) is not None)
print("selftest: all pass" if ok else "selftest: FAILURES")
sys.exit(0 if ok else 1)
