# Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2)

**Status:** minor (partial) · **Source:** Aigner, De Marco, Montangero, The plurality problem with three colors and more, Theor. Comput. Sci. 337 (2005), https://doi.org/10.1016/j.tcs.2004.12.035 · **Field:** comparison algorithms

> **Minor result / stepping stone, not published.** Exact values for n = 2..7 come from what is in effect an exhaustive search; they are evidence, not the result (Josh 11/30: "im only looking for important results"). The open target is the general statement: a lower bound for L3(n) above 3⌊n/2⌋ − 2 for all n, toward ⌊5n/3⌋ − 2. The problem is back in the queue with that target.

## What was proved

For 2 ≤ n ≤ 7 balls with three colours, the least worst-case number of same/different comparisons needed to find a plurality-colour ball or show there is none is exactly ⌊5n/3⌋ − 2 (1, 3, 4, 6, 8, 9), so the paper's upper bound is the exact value in these cases; nothing is proved for n > 7.

Lean file: [`PluralityProblemWithThreeColours.lean`](PluralityProblemWithThreeColours.lean) (also built as `LeanConjectures.Minor.PluralityProblemWithThreeColours`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `ours` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

- ✅ no sorry/admit/axiom/native_decide
- ✅ has at least one CLAIM
- ✅ at least 3 `example` sanity tests for our own definitions
- ✅ compiles (lake build)
- ✅ axioms only propext/Classical.choice/Quot.sound
- Independent statement review (Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context)): faithful. Gemini 4 Hydrogen: None. Ran `lake env lean work/plurality-problem-with-three-colours/review_check.lean` (exit code 0): passed `by decide` and sanity proofs for `count`, `IsPlur` (including plurality-without-majority `![0, 0, 1, 2]`, ties `![0, 0, 1, 1, 2]`, monochromatic `![2, 2, 2]`, and single-ball `![1]`), `Verdict`, `Tree.depth`, `Tree.run`, `Tree.Correct` (positive for `optTree2` and `tree3.toTree 3`, negative for `badTree2`), `L3 0 = 0`, `L3 1 = 0`, simultaneous satisfiability of `2 <= n <= 7` in `L3_small` for all `n` in `{2, 3, 4, 5, 6, 7}`, `#eval` of `(n, 5 * n / 3 - 2)` giving `[(2, 1), (3, 3), (4, 4), (5, 6), (6, 8), (7, 9)]`, and `#print axioms PluralityThree.L3_small` (`[propext, Classical.choice, Quot.sound]`); nothing failed. | Claude Fable 5.2: No faithfulness problems found. The paper itself was not fetched: definitions were compared with the problem statement in the task and the file header, plus the reviewer's recollection of the paper. Definitions (Colouring, Tree, depth, run, count, IsPlur, Verdict, Correct, L3 as sInf of depths of correct decision trees) match that game: yes/no same-colour queries, output a plurality ball (strictly more than each other colour) or 'no plurality'. Scratch file work/plurality_review_scratch_075024.lean (imports the module, which is byte-identical to the prompt's file) ran with lake env lean with no errors. PASSED: decide examples for count/IsPlur/Verdict on standard cases (3-1-1 plurality, 2-1-1 plurality without majority, 2-2-1 tie has none, single ball), no 0-question strategy is correct for n=2, the 1-question strategy is Correct and a wrong one is rejected, depth = longest branch, hypotheses 2 ≤ n ≤ 7 are satisfiable and L3_small yields L3 2..7 = 1,3,4,6,8,9, the set defining L3 is nonempty (not the sInf ∅ = 0 default). An independent brute-force game search written by the reviewer (#eval) gives minimal depth [1,3,4,6] for n=2..5, matching. #print axioms L3_small: propext, Classical.choice, Quot.sound only (no sorry, no native_decide). NOT CHECKED independently: the n=6 brute force did not finish in 10 minutes, so n=6 and n=7 rest on the file's kernel-checked certificates only. Notes, harmless: queries may name the same ball twice (does not change L3); the statement excludes n<2 where natural subtraction would distort the formula; small cases only, so label is partial, the general gap for n>7 stays open.

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py LeanConjectures/Minor/PluralityProblemWithThreeColours.lean`

## Who did what

Plan picked in the crosscheck: Claude Fable 5.2. Lean proof: Claude Fable 5.2.
- Gemini 4 Hydrogen: faithful
- Claude Fable 5.2: faithful-fresh, novelty

## Why we believe it was open

- (none confirmed)

open check done in the first round

Round log date: 2026-11-30.
