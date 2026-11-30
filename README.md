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
*Updated 2026-11-29 21:20 (Arizona time) by the loop.*

- **Results:** 0 verified or counterexample, 0 partial
- **Not counted:** 2 where prior work turned up, 4 already solved before we started, 1 attempts without a verified result
- **Queue:** 66 problems waiting, 0 awaiting an independent review
- **Working on now:** Recursive teaching dimension: a class with RTD/VCD > 5/3, or VCD = 2 with RTD = 4; Labeled sample compression of size exactly d for VC dimension d, on small domains; Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2); Degree vs sensitivity exponent: improve log₃6 ≈ 1.631 (upper limit 2)

Latest rounds (newest first; full list in [HISTORY.md](HISTORY.md)):

- 2026-11-29 Karmarkar–Karp differencing on three machines: exact worst-case ratio between 7/6 and 11/9: skipped, already settled (https://doi.org/10.5281/zenodo.24635374)
- 2026-11-29 Fourier min-entropy/influence constant: a Boolean function with ratio above 128/45: skipped, already settled (https://arxiv.org/abs/2212.07713)
- 2026-11-29 Avoiding threshold of synchronizing automata: always at most 2n−2? (Conj. 2): no verified result (Claude Fable 5.2, Gemini 4 Hydrogen)
- 2026-11-29 Scout (Claude Fable 5.2) added 10 problems to TABLE.md
- 2026-11-29 Greedy superstring: exact worst-case ratio for strings of length 4 and of length 5: skipped before any model call, other AI efforts are on it (4 other repos: Asit-Kumar-Mohapatra/Design-and-Analysis-of-Algorithm-DAA-Assignments-2026, buberlo/veriscs, facebookresearch/atlas-lean, tamnd/algorithm)
- 2026-11-29 Three-state rendezvous time in synchronizing automata: linear, with worst case ⌊4n/3⌋? (Conj. 11, k = 3): skipped before any model call, other AI efforts are on it (2 other repos: VladimirReshetnikov/ProveIt, elder-plinius/V3R1T4S)
- 2026-11-29 No-clash teaching dimension: stopped before any Lean work. Gemini found that Ideosphere (an AI-run journal) already published the 5-point census, the counterexample to the withdrawn proof's Lemma 2, and Lean witnesses (Sept 2026). Fable's plan would have repeated it.
- 2026-11-29 WOWII Conj. 84: relabelled **prior work found**. Our Lean-verified partial result (Gemini; statement review by Fable) is not counted: the novelty check found a claimed full Lean proof in open-math-agents (PR #3709, 11/27) and our easy cases in other Lean repos.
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
