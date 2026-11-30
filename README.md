# Open problems in theoretical computer science and learning theory

Proofs, counterexamples, and partial results on open problems in theoretical computer science, learning theory, algorithmic game theory, and the combinatorics behind them. Includes Lean 4 formalizations and reproducible verification code.

Each problem is worked independently by Claude Fable 5.2, GPT-6.2 and Gemini 4. The models then review each other's approaches, the strongest one is formalized, and a model that did not write the proof checks that the Lean statement says what we claim.

Curated by Josh Wright with Claude Fable 5.2, Claude Opus 5.5, GPT-6.2 and Gemini 4.

[Search the collection](https://joshwright22.github.io/tcs-conjectures/) · [Problems being worked](TABLE.md) · [History](HISTORY.md) · [Verification](#verification)

## Results

✅ Lean-verified · 🟡 partial result (special case or weaker bound), Lean-verified · ⬜ not formalized

<!-- RESULTS START -->
| Problem | Lean | Problem | Lean |
| :--- | :---: | :--- | :---: |
| **1.** [WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G)](results/wowii-conj-84/) | 🟡 |  |  |
<!-- RESULTS END -->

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
