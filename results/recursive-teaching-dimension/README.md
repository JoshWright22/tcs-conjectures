# Recursive teaching dimension: a class with RTD/VCD > 5/3, or VCD = 2 with RTD = 4

**Status:** prior work found · **Source:** https://proceedings.mlr.press/v40/Simon15b.html · **Field:** learning theory

> **Note:** a later search found this may already be known: https://jmlr.org/papers/volume15/doliwa14a/doliwa14a.pdf. The only quantitative consequence (VCD 2, RTD 3, ratio 3/2) is already published and with a smaller witness: Warmuth's class on 5 points (Doliwa-Fan-Simon-Zilles, JMLR 2014, Fig. 1, proved minimal there); Kuhlmann 1999 had 3/2 earlier and Chen-Cheng-Tang 2016 have 5/3. The gluing lemma itself was not found stated verbatim (their Lemma 16 is the product on disjoint domains, a different composition), but it is an immediate corollary of their Lemma 4 (RTD = max over subclasses of TS_min) plus the observation that the other block looks like the empty concept. No overlap in the Zenodo/rStation f(3,6)=2 notes, the Ideosphere census, formal-conjectures, Mathlib or GitHub Lean repos. Not individually checked: Google Scholar/Semantic Scholar cited-by, ECCC, MathOverflow/TCS.SE, Open Problem Garden, Omega tracker, Principia Math; the solved-conjectures and formal-conjectures PR searches ran but their output was not visible. Verdict: a folklore-level reduction with a known, non-record instance; not a citable new result.

## What was proved

Proves a gluing lemma: if a family F of nonempty concepts has VC dimension at most d together with the empty concept, and every concept of F has teaching dimension at least t in that class, then two disjoint copies of F form a class with VC dimension at most d and recursive teaching dimension at least t; an explicit 8-point instance gives VCD ≤ 2 and RTD ≥ 3 (ratio 3/2, already known), so the open problem is not answered.

Lean file: [`RecursiveTeachingDimension.lean`](RecursiveTeachingDimension.lean) (also built as `LeanConjectures.RecursiveTeachingDimension`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `ours` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

- ✅ no sorry/admit/axiom/native_decide
- ✅ has at least one CLAIM
- ✅ at least 3 `example` sanity tests for our own definitions
- ✅ compiles (lake build)
- ✅ axioms only propext/Classical.choice/Quot.sound
- Independent statement review (Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context)): faithful. Gemini 4 Hydrogen: All scratch checks in work/review_rtd_stmt.lean passed with exit code 0 under lake env lean (verified empty/singleton classes, TSmin < RTD on nestedClass, exact values vcDim=2 and TD=2/3 on insert empty pointed4, exact values vcDim=2, TSmin=3, RTD=3 on glue pointed4, and simultaneous satisfiability of glue_pointed hypotheses on singleton1 and pointed4); no failures or definition mismatches. | Claude Fable 5.2: Scratch file work/recursive-teaching-dimension/review_stmt_scratch.lean ran clean under lake env lean; all checks passed, none failed. Passed: pointed4 has 8 concepts, glue pointed4 has 16, empty concept in neither; insert ∅ pointed4 and glue pointed4 each shatter a 2-set so VC dimension is exactly 2; RTD is 0 on the empty class, 0 on a one-concept class, 2 on the power set of 2 points; the TD hypothesis fails at t=4 for pointed4 so t=3 is not vacuous; axioms are only propext, Classical.choice, Quot.sound. Definitions of teaching set, TD, TSmin and RTD (least order of a duplicate-free teaching plan) match the standard ones. Caveats: the paper was not re-fetched, comparison used the problem statement given in the task; glue_pointed is a reduction lemma rather than a special case of the open problem; glued_example only reaches ratio 3/2, below the known 5/3, and is not new (the file says so); it states vcDim ≤ 2 and 3 ≤ RTD rather than equalities, and no upper bound on its RTD was checked. No class with RTD/VCD > 5/3 or with VCD = 2 and RTD = 4 is exhibited.

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py LeanConjectures/RecursiveTeachingDimension.lean`

## Who did what

Plan picked in the crosscheck: Claude Fable 5.2. Lean proof: Claude Fable 5.2.
- Claude Fable 5.2: open, sketch, formalize1, faithful-fresh, novelty
- Gemini 4 Hydrogen: check, faithful

## Why we believe it was open

- https://arxiv.org/abs/2505.03223
- https://arxiv.org/abs/2611.25011
- https://doi.org/10.5281/zenodo.24120154
- https://ideosphere.ai/papers/tsmin-census
- https://proceedings.mlr.press/v40/Simon15b.html
- https://api.datacite.org/dois?query=%22recursive+teaching+dimension%22

No class with RTD/VCD > 5/3 and no VCD-2 class with RTD 4 found in arXiv, DataCite/Zenodo, citation indexes, GitHub or the conjecture repos as of 2026-11-30; neither is ruled out. Scholar, DBLP, MathOverflow and a few other venues were not queried directly.

Round log date: 2026-11-30.
