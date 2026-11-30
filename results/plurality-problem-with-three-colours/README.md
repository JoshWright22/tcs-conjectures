# Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2)

**Status:** partial · **Source:** Aigner, De Marco, Montangero, The plurality problem with three colors and more, Theor. Comput. Sci. 337 (2005), https://doi.org/10.1016/j.tcs.2004.12.035 · **Field:** comparison algorithms

## What was proved

For 2 ≤ n ≤ 7 balls with three colours, the exact worst-case number of same-colour comparisons needed to find a plurality ball or declare that none exists is ⌊5n/3⌋ − 2 (1, 3, 4, 6, 8, 9), so the Aigner–De Marco–Montangero upper bound is tight for these n; nothing is proved for n > 7.

Lean file: [`PluralityProblemWithThreeColours.lean`](PluralityProblemWithThreeColours.lean) (also built as `LeanConjectures.PluralityProblemWithThreeColours`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `ours` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

- ✅ no sorry/admit/axiom/native_decide
- ✅ has at least one CLAIM
- ✅ at least 3 `example` sanity tests for our own definitions
- ✅ compiles (lake build)
- ✅ axioms only propext/Classical.choice/Quot.sound
- Independent statement review (Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context)): faithful. Gemini 4 Hydrogen: None. Scratch check work/review_plurality_independent.lean passed with exit code 0 under `lake env lean`: verified `count`, `IsPlur`, `Verdict`, `Tree.depth`, `Tree.run`, `Tree.Correct` (via `unfold Tree.Correct; decide` on valid/invalid strategies for n=0..3), `L3 0 = 0`, `L3 1 = 0`, `#eval` outputs, and simultaneous satisfiability of the `L3_small` hypotheses for all n in 2..7. Minor harmless note: `Tree.ask` permits querying `i = j`, which cannot lower `L3`. | Claude Fable 5.2: No faithfulness problems found. Definitions match the paper's model: L3 n = sInf of depths of correct adaptive yes/no 'same colour?' decision trees over all 3^n colourings; output is a ball of the strictly largest colour class or 'no plurality'; colourings may use fewer than 3 colours. Self-queries (i = j) are allowed but useless and do not change L3. Hypotheses 2 ≤ n ≤ 7 are satisfiable and 5*n/3-2 has no Nat truncation there. PASSED (work/plurality-problem-with-three-colours/faithful_fresh_075355.lean, lake env lean, exit code 0): count/IsPlur/Verdict on majority, plurality-without-majority (2,1,1), ties (2,2 / 2,2,1 / 1,1,1), monochromatic and n=1 cases; Tree.depth is worst case; the 1-question n=2 strategy is Correct and all three 0-question leaves are not; a hand-written 3-question n=3 strategy is Correct and a 2-question truncation is not; the sInf set is nonempty for n=2,3; L3 2..7 = 1,3,4,6,8,9 from L3_small; these lie within the paper's bounds 3⌊n/2⌋−2 ≤ L3 ≤ ⌊5n/3⌋−2; #print axioms gives only propext, Classical.choice, Quot.sound (no sorry, no native_decide). Independent Python minimax brute force (not using the file's certificates) gives L3 = 1,3,4,6 for n = 2..5, matching. FAILED: nothing. Not done: brute force for n = 6,7 (they rest on the kernel-checked certificates), and the paper was not re-fetched; the comparison uses the bounds quoted in the task and the standard model from memory. Label is partial (small cases only), not the full open problem.

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py LeanConjectures/PluralityProblemWithThreeColours.lean`

## Who did what

Plan picked in the crosscheck: Claude Fable 5.2. Lean proof: Claude Fable 5.2.
- Claude Fable 5.2: faithful-fresh, novelty
- Gemini 4 Hydrogen: faithful

## Why we believe it was open

- (none confirmed)

open check done in the first round

Round log date: 2026-11-30.
