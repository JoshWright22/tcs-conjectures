# Reviews

Every review the round ran, in order. A failed model call is recorded as no vote.

## faithful · Claude Fable 5.2

The `partial` label is right: `conjecture84_partial` is a genuine special case of WOWII Conjecture 84, and it is not vacuous.

**Statement check**
- The theorem has the same binders, the same hypotheses (`G.Connected`, `0 < G.minDegree`) and a character-for-character identical conclusion to formal-conjectures `conjecture84`. The only addition is `hcase : 2 ≤ G.minDegree ∨ G.radius.toNat ≤ 3 ∨ 2 * G.radius.toNat - 1 ≤ G.diam`.
- It introduces no definitions of its own; `largestInducedTreeSize`, `radius`, `minDegree` and `diam` all come from formal-conjectures or Mathlib.
- The natural-number subtraction in `2 * G.radius.toNat - 1` is harmless, because the radius is at least 1 on a nontrivial connected graph.
- The case left open is non-empty: C8 with one pendant vertex has δ = 1, radius 4 and diameter 5 < 7 (worked out by hand, not in Lean). So this must not be labelled `verified`.

**Lean sanity tests** (`work/wowii-conj-84/ReviewFable.lean`, run with `lake env lean` after building the module; all passed, no errors):
- **Axioms:** `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`; the file has no `sorry` or `native_decide`.
- **Special case:** the partial statement is proved in one line by applying formal-conjectures `conjecture84` directly.
- **Definitions on small graphs:** `minDegree` of K2, K3, K4 is 1, 2, 3 by `decide`; `radius.toNat` of K2 and K3 is 1; `diam` of K3 is 1.
- **Induced-tree size:** `largestInducedTreeSize K3 ≤ 2`, proved by exhibiting the triangle as a cycle, so the definition really is "induced and acyclic".
- **Hypotheses hold together, δ = 1 branch:** on K2 the theorem gives `tree(K2) ≥ 2`, and with the trivial upper bound `tree(K2) = 2`, so the bound is tight there.
- **Hypotheses hold together, δ ≥ 2 branch:** the theorem instantiates on K3.

Two small caveats on what was not tested: the third disjunct (`2·rad − 1 ≤ diam`) was not instantiated on its own concrete graph, and I did not compare against the WOWII web page beyond the verbatim statement quoted in the formal-conjectures file. Also, the δ ≥ 2 branch is the easy part (it follows from rad ≤ diam < tree); the real content is the δ = 1 cases.

The scratch file is left uncommitted in `work/wowii-conj-84/`.

```json
{"faithful": true, "label": "partial", "describe": "For a connected finite simple graph G, the WOWII Conjecture 84 inequality tree(G) ≥ 2·rad(G)/δ(G) is proved in Lean whenever δ(G) ≥ 2, or rad(G) ≤ 3, or diam(G) ≥ 2·rad(G) − 1 (which includes all trees); the case δ(G) = 1, rad(G) ≥ 4, diam(G) < 2·rad(G) − 1 remains open.", "issues": "No faithfulness issues. Statement is the formal-conjectures conjecture84 (identical binders, hypotheses, conclusion) plus one extra disjunctive hypothesis hcase; no new definitions. Scratch file work/wowii-conj-84/ReviewFable.lean, run with lake env lean, all passed: axioms are only propext/Classical.choice/Quot.sound; partial statement follows in one line from FC conjecture84; minDegree of K2/K3/K4 = 1/2/3 by decide; radius.toNat of K2, K3 = 1; diam K3 = 1; largestInducedTreeSize K3 ≤ 2 (triangle is a cycle); hypotheses hold together on K2 (δ=1, rad≤3 branch, giving tree(K2)=2, bound tight) and on K3 (δ≥2 branch). Nothing failed. Not tested: third disjunct (2·rad−1 ≤ diam) not instantiated on its own concrete graph; source checked only against the verbatim WOWII statement quoted in the FC file. Remaining open case is non-empty by hand (C8 plus a pendant vertex: δ=1, rad=4, diam=5), so label must stay partial. Note: the δ≥2 branch is easy (rad ≤ diam < tree); the substance is δ=1 with rad ≤ 3 or diam ≥ 2·rad−1."}
```

## faithful · GPT-6.2 Astra

Your ChatGPT usage limit was reached. Check ChatGPT Usage settings for your available allowance.
