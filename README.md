# Open problems in theoretical computer science and learning theory

Proofs, counterexamples, and partial results on open problems in theoretical computer science, learning theory, algorithmic game theory, and the combinatorics behind them. Includes Lean 4 formalizations and reproducible verification code.

Claude Fable 5.2 leads each problem: it checks the problem is still open, finds an approach and writes the Lean proof. Gemini 4 checks the approach before any Lean work starts. When the proof compiles, two reviews compare the Lean statement with the source: one by Gemini 4, and one by a fresh Fable session that sees only the source and the Lean file. GPT-6.2 fills in when another model is out of usage.

Curated by Josh Wright with Claude Fable 5.2, Claude Opus 5.5, GPT-6.2 and Gemini 4.

[Search the collection](https://joshwright22.github.io/tcs-conjectures/) · [Full catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [Lean status](docs/lean-status.md) · [Problems being worked](TABLE.md) · [History](HISTORY.md) · [Rules for agents](AGENTS.md)

## Results

✅ Lean-verified · 🟡 partial result (special case or weaker bound), Lean-verified · ⬜ not formalized

<!-- RESULTS START -->
No results yet. The loop is working through [TABLE.md](TABLE.md).
<!-- RESULTS END -->

## Progress

<!-- PROGRESS START -->
*Updated 2026-11-30 10:54 (Arizona time) by the loop.*

- **Results:** 0 verified or counterexample, 0 partial
- **Not counted:** 1 [minor stepping stones](CONTENTS.md#minor-results-and-stepping-stones-not-published) (Lean-verified, below the importance bar), 3 where prior work turned up, 3 already solved before we started, 29 others are working on, 32 skipped as too minor to be worth compute, 1 attempts without a verified result
- **Queue:** 10 problems waiting, 0 awaiting an independent review
- **Working on now:** Labeled sample compression of size exactly d for VC dimension d, on small domains; Turan graph property sensitivity conjecture: every nontrivial graph property on n vertices has sensitivity at least n - 1, for n up to 6 or 7; Degree vs sensitivity exponent: improve log₃6 ≈ 1.631 (upper limit 2); Block sensitivity versus sensitivity separation: beat bs = (2/3)s^2 - (1/3)s (Ambainis-Sun), or the exact maximum of bs for s = 3, 4

Latest rounds (newest first; full list in [HISTORY.md](HISTORY.md)):

- 2026-11-30 Plurality problem with three colours: the n = 2..7 exact values were moved out of Results to results/minor/. They came from what is in effect an exhaustive search and settle nothing general (Josh: "im only looking for important results"); the problem is re-queued for a general lower bound above 3⌊n/2⌋ − 2. Queue re-scored for importance: 32 rows skipped as minor, 4 rewritten to the general target.
- 2026-11-30 Additive squares over 4 or 5 integers: avoidable?: no verified result (Claude Fable 5.2)
- 2026-11-30 EFX for three agents and nine additive chores: skipped, already settled (https://arxiv.org/abs/2609.10585)
- 2026-11-30 Scout (Claude Fable 5.2) added 5 problems to TABLE.md
- 2026-11-30 Recursive teaching dimension: a class with RTD/VCD > 5/3, or VCD = 2 with RTD = 4: Lean-verified partial result by Claude Fable 5.2, not counted: prior work found (https://jmlr.org/papers/volume15/doliwa14a/doliwa14a.pdf).
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): **partial**. For 2 ≤ n ≤ 7 balls with three colours, the least worst-case number of same/different comparisons needed to find a plurality-colour ball or show there is none is exactly ⌊5n/3⌋ − 2 (1, 3, 4, 6, 8, 9), Lean proof: Claude Fable 5.2; statement review: Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context).
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): **partial**. For 2 ≤ n ≤ 7 balls with three colours, the exact worst-case number of same-colour comparisons needed to find a plurality ball or declare that none exists is ⌊5n/3⌋ − 2 (1, 3, 4, 6, 8, 9), so the Aign Lean proof: Claude Fable 5.2; statement review: Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context).
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): **partial**. For 2 ≤ n ≤ 7 balls coloured with three colours, the minimum worst-case number of pairwise same-colour comparisons needed to find a plurality ball or state that none exists is exactly ⌊5n/3⌋ − 2 (1, 3 Lean proof: Claude Fable 5.2; statement review: Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context).
<!-- PROGRESS END -->

## Verification

Every Lean result is checked by [`scripts/verify.py`](scripts/verify.py):

- the file builds with `lake build` against Mathlib, with no `sorry`, `admit`, new axioms or `native_decide`;
- `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`;
- when the problem is already stated in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (pinned commit `d0fda09`), the kernel checks that our theorem has exactly that statement, or its negation for a counterexample;
- when we wrote the statement ourselves, a model that did not write the proof compares it with the source paper.

To reproduce a result:

```sh
lake exe cache get
py -3.12 scripts/verify.py LeanConjectures/<File>.lean
```

Only important results are published: a fresh model session that sees only the problem and a one-sentence description scores each result for importance, and only 7/10 or more goes in Results. Smaller Lean-verified results (small-case tables, special cases) are kept as stepping stones in [results/minor/](results/minor/) and listed in [CONTENTS.md](CONTENTS.md), not counted. Results are labelled by what was checked, nothing more. A result found later to be already known is marked as such in its folder and in the table.
