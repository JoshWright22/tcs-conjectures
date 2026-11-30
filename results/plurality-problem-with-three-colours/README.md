# Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2)

**Status:** partial · **Source:** Aigner, De Marco, Montangero, The plurality problem with three colors and more, Theor. Comput. Sci. 337 (2005), https://doi.org/10.1016/j.tcs.2004.12.035 · **Field:** comparison algorithms

## What was proved

For 2 ≤ n ≤ 7 balls coloured with three colours, the minimum worst-case number of pairwise same-colour comparisons needed to find a plurality ball or state that none exists is exactly ⌊5n/3⌋ − 2 (1, 3, 4, 6, 8, 9), so the paper's upper bound is tight for these n; nothing is proved for n > 7.

Lean file: [`PluralityProblemWithThreeColours.lean`](PluralityProblemWithThreeColours.lean) (also built as `LeanConjectures.PluralityProblemWithThreeColours`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `ours` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

- ✅ no sorry/admit/axiom/native_decide
- ✅ has at least one CLAIM
- ✅ at least 3 `example` sanity tests for our own definitions
- ✅ compiles (lake build)
- ✅ axioms only propext/Classical.choice/Quot.sound
- Independent statement review (Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context)): faithful. Gemini 4 Hydrogen: None. Ran `lake env lean work/review_plurality_stmt.lean` (exit code 0); all `by decide` checks passed for `count`, `IsPlur` (plurality, two-way/three-way ties, monochromatic, and 3-colour colourings), `Verdict`, `Tree.depth`/`Tree.run`/correctness on `n = 2, 3`, simultaneous satisfiability of `2 <= n` and `n <= 7`, and `L3 2..7 = 1, 3, 4, 6, 8, 9`; `#print axioms L3_small` returned `[propext, Classical.choice, Quot.sound]`; 0 checks failed. | Claude Fable 5.2: No faithfulness problems found. The claim L3_small is a genuine special case (n = 2..7), not the full open question, so 'partial' is right. Definitions match the source problem: L3 n is the sInf of depths of correct adaptive yes/no 'same colour?' decision trees over all 3^n colourings; the verdict is a ball whose colour class is strictly larger than each other class, or 'none' exactly when no such ball exists. Asking a ball against itself is allowed but harmless. Hypotheses 2 ≤ n ≤ 7 are jointly satisfiable; no sorry, native_decide or added axioms (#print axioms: propext, Classical.choice, Quot.sound). Scratch file work/plurality-problem-with-three-colours/review_scratch_075154.lean passed with exit 0: count/IsPlur/Verdict on standard cases (3-1-1 split, 2-1-1 plurality without majority, 2-2-1 tie has no plurality, 'none' rejected when a plurality exists, single ball); Tree.Correct rejects both 0-question strategies and a wrong 1-question strategy for n=2, accepts the right one, accepts the natural 3-question strategy for n=3 and rejects a 1-question one; formula values [1,3,4,6,8,9] lie within the paper's lower bound values [1,1,4,4,7,7]. Independent Python brute-force minimax (review_minimax_075154.py) gives 1,3,4,6 for n=2..5, matching the theorem; n=6,7 were not brute-forced independently and rest on the kernel-checked certificates. Nothing failed. Caveat: the paper PDF could not be fetched (HTTP 403 from ScienceDirect and CORE), so the definitions were compared with the task's problem statement and the arXiv abstracts of follow-up papers 1203.1398 and 1708.05864, not line by line with the paper's text.

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py LeanConjectures/PluralityProblemWithThreeColours.lean`

## Who did what

Plan picked in the crosscheck: Claude Fable 5.2. Lean proof: Claude Fable 5.2.
- Gemini 4 Hydrogen: faithful
- Claude Fable 5.2: faithful-fresh, novelty

## Why we believe it was open

- (none confirmed)

open check done in the first round

Round log date: 2026-11-30.
