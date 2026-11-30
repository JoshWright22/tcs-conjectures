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
*Updated 2026-11-30 04:01 (Arizona time) by the loop.*

- **Results:** 0 verified or counterexample, 0 partial
- **Not counted:** 2 where prior work turned up, 31 already solved before we started, 1 attempts without a verified result
- **Queue:** 40 problems waiting, 1 awaiting an independent review
- **Working on now:** Labeled sample compression of size exactly d for VC dimension d, on small domains

Latest rounds (newest first; full list in [HISTORY.md](HISTORY.md)):

- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
- 2026-11-30 Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2): Lean proof by Claude Fable 5.2 verified; independent statement review pending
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

Results are labelled by what was checked, nothing more. A result found later to be already known is marked as such in its folder and in the table.
