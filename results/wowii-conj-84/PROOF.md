# Proof

The Lean file [`WowiiConj84.lean`](WowiiConj84.lean) is the proof of record; this page keeps the written argument the Lean proof was built from.

## Written sketch (gemini)

# Sketch for WOWII Conjecture 84

## 1. Exact Claim

Let `α` be a finite nontrivial type with decidable equality, and let `G : SimpleGraph α` (`[DecidableRel G.Adj]`) be a connected simple graph with positive minimum degree (`hδ : 0 < G.minDegree`).

We prove WOWII Conjecture 84 whenever at least one of the following holds:
1. `2 ≤ G.minDegree` (the known minimum-degree ≥ 2 regime),
2. `G.radius.toNat ≤ 3` (covering the open `G.minDegree = 1` case for all radii `r ≤ 3`), or
3. `2 * G.radius.toNat - 1 ≤ G.diam` (covering `G.minDegree = 1` whenever `diam(G) ≥ 2·rad(G) - 1`, which includes all trees).

Formally:
```lean
theorem conjecture84_partial (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree)
    (hcase : 2 ≤ G.minDegree ∨ G.radius.toNat ≤ 3 ∨ 2 * G.radius.toNat - 1 ≤ G.diam) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ)
```

*(Note on why the full `δ = 1` case is left open here: by Fan Chung's theorem / Erdős–Saks–Sós 1986, `path(G) ≥ 2·rad(G) - 1` holds for all connected graphs, which is already a standalone file in `FormalConjectures` (`GraphConjecture31.lean`, still `sorry`). Even assuming Chung's theorem, bridging the gap from `2·rad(G) - 1` to `2·rad(G)` when `δ(G) = 1` and `rad(G) ≥ 4` requires a general structural argument beyond finite case analysis. Our partial result settles `δ ≥ 2`, `diam ≥ 2·rad - 1`, and the first three non-trivial radius cases `rad ∈ {1, 2, 3}` of `δ = 1`.)*

---

## 2. Kind

`partial`

---

## 3. Proof, Step by Step

### Step 1: Diametral-path lower bound (`G.diam + 1 ≤ largestInducedTreeSize G`)
1. By `SimpleGraph.exists_dist_eq_diam`, obtain `u, v : α` with `G.dist u v = G.diam`.
2. By `SimpleGraph.Connected.exists_path_of_dist`, obtain a walk `p : G.Walk u v` with `p.IsPath` and `p.length = G.diam`.
3. By `SimpleGraph.Walk.induce_support_isTree_of_length_eq_dist`, `(G.induce (p.support.toFinset : Set α)).IsTree`.
4. Since `p.IsPath`, `p.support.Nodup` holds (`Walk.IsPath.support_nodup`), so `p.support.toFinset.card = p.support.length = p.length + 1 = G.diam + 1`.
5. By `SimpleGraph.card_le_largestInducedTreeSize`, `G.diam + 1 ≤ largestInducedTreeSize G`.

### Step 2: Radius–diameter bound (`G.radius.toNat ≤ G.diam`)
1. Since `[Nontrivial α]`, `[Nonempty α]` holds, and `G.Connected` implies `G.ediam ≠ ⊤` (`SimpleGraph.connected_iff_ediam_ne_top`).
2. Using `SimpleGraph.radius_le_ediam` (`G.radius ≤ G.ediam`) and `ENat.toNat_le_toNat`, we obtain `G.radius.toNat ≤ G.ediam.toNat = G.diam`.

### Step 3: Case `2 ≤ G.minDegree`
1. From Steps 1–2, `G.radius.toNat + 1 ≤ largestInducedTreeSize G`, so `(G.radius.toNat : ℝ) ≤ (largestInducedTreeSize G : ℝ)`.
2. Since `2 ≤ (G.minDegree : ℝ)`, `2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ 2 * (G.radius.toNat : ℝ) / 2 = (G.radius.toNat : ℝ) ≤ (largestInducedTreeSize G : ℝ)`.

### Step 4: Case `G.minDegree = 1` and `2 * G.radius.toNat - 1 ≤ G.diam`
1. Since `G.minDegree = 1`, the LHS equals `2 * (G.radius.toNat : ℝ)`.
2. By `2 * G.radius.toNat - 1 ≤ G.diam` and Step 1, `2 * G.radius.toNat ≤ G.diam + 1 ≤ largestInducedTreeSize G` (checked cleanly in `ℕ`, including `G.radius.toNat = 0` via `one_le_largestInducedTreeSize`).

### Step 5: Case `G.minDegree = 1` and `G.radius.toNat ≤ 3`
Since `[Nontrivial α]` and `G.Connected`, `G.radius ≠ 0` (`radius_ne_zero_of_nontrivial`) and `G.radius ≠ ⊤` (`radius_ne_top_iff`), so `G.radius.toNat ∈ {1, 2, 3}`.
By `SimpleGraph.exists_minimal_degree_vertex`, obtain `u : α` with `G.degree u = G.minDegree = 1`. By `SimpleGraph.degree_eq_one_iff_existsUnique_adj`, obtain `v₀ : α` with `G.Adj u v₀` and `∀ w, G.Adj u w → w = v₀`.

- **Subcase `G.radius.toNat = 1`** (target `2 ≤ largestInducedTreeSize G`):
  Build the induced tree `{u, v₀}` from `{u}` (`IsTree.of_subsingleton`) via `IsTree.induce_insert_of_unique_adj`. Its cardinality is `2`.

- **Subcase `G.radius.toNat = 2`** (target `4 ≤ largestInducedTreeSize G`):
  1. Since `G.radius ≤ G.eccent v₀` (`radius_le_eccent`) and `G.eccent v₀ ≠ ⊤`, `exists_edist_eq_eccent_of_finite` gives `x : α` with `2 ≤ G.dist v₀ x`.
  2. Taking a shortest walk `p : G.Walk v₀ x` (`p.length = G.dist v₀ x ≥ 2`) and peeling off its first two edges gives `v₀ - v₁ - v₂` as a length-2 prefix subwalk of `p`, so by `length_eq_dist_of_subwalk`, `G.dist v₀ v₂ = 2` (hence `v₀ ≠ v₂` and `¬ G.Adj v₀ v₂`, and `v₀, v₁, v₂` are pairwise distinct).
  3. Since `u`'s unique neighbor is `v₀`, `u ∉ {v₀, v₁, v₂}` and `u` is non-adjacent to `v₁, v₂`.
  4. Starting from `{v₀}`, apply `IsTree.induce_insert_of_unique_adj` three times to insert `u`, `v₁`, `v₂` in order, yielding an induced tree `{u, v₀, v₁, v₂}` of cardinality `4`.

- **Subcase `G.radius.toNat = 3`** (target `6 ≤ largestInducedTreeSize G`):
  1. As above, `3 ≤ G.eccent v₀` yields a shortest path prefix `v₀ - v₁ - v₂ - v₃` of length `3` with `G.dist v₀ v₃ = 3` (pairwise distinct, `G.Adj v₀ v₁`, `G.Adj v₁ v₂`, `G.Adj v₂ v₃`, and no chords `v₀ ~ v₂`, `v₀ ~ v₃`, `v₁ ~ v₃`).
  2. Similarly, `3 ≤ G.eccent v₁` yields `y : α` with `3 ≤ G.dist v₁ y` and a shortest path prefix `v₁ - z - w - y` of length `3` with `G.dist v₁ y = 3` (pairwise distinct, `G.Adj v₁ z`, `G.Adj z w`, `G.Adj w y`, and no chords `v₁ ~ w`, `v₁ ~ y`, `z ~ y`).
  3. Distance facts from `G.dist v₁ y = 3` (via `Connected.dist_triangle`):
     - `G.dist v₁ u ≤ 2`, `G.dist v₁ v₀ = 1`, `G.dist v₁ v₁ = 0`, `G.dist v₁ v₂ = 1`, `G.dist v₁ v₃ = 2`, so `y ∉ {u, v₀, v₁, v₂, v₃}` and `y` is not adjacent to any of `u, v₀, v₁, v₂`.
     - Since `G.Adj w y` and `G.dist v₁ y = 3`, `2 ≤ G.dist v₁ w`, so `w ∉ {u, v₀, v₁, v₂}` (`w = u` would force `G.Adj u y`, impossible since `y ≠ v₀`) and `¬ G.Adj v₁ w` (and `¬ G.Adj u w`).
  4. Now split into 9 exhaustive subcases, each producing a 6-element induced tree built via `IsTree.of_subsingleton` + 5 applications of `IsTree.induce_insert_of_unique_adj` (all verified by `work/wowii-conj-84/verify_9cases.py`):
     - **Case 1** (`G.Adj y v₃`): `{u, v₀, v₁, v₂, v₃, y}` (inserting `u, v₀, v₁, v₂, v₃, y`). Note `w ≠ v₃` in all remaining cases (`¬ G.Adj y v₃` and `G.Adj w y`).
     - **Case 2a** (`¬ G.Adj y v₃`, `G.Adj w v₂`, `¬ G.Adj w v₀`): `{u, v₀, v₁, v₂, w, y}`.
     - **Case 2b** (`¬ G.Adj y v₃`, `G.Adj w v₂`, `G.Adj w v₀`, `¬ G.Adj w v₃`): `{u, v₀, w, y, v₂, v₃}`.
     - **Case 2c** (`¬ G.Adj y v₃`, `G.Adj w v₂`, `G.Adj w v₀`, `G.Adj w v₃`): `{u, v₀, v₁, w, v₃, y}`.
     - **Case 2d** (`¬ G.Adj y v₃`, `¬ G.Adj w v₂`, `G.Adj w v₀`): `{u, v₀, v₁, v₂, w, y}`.
     - In the remaining cases (`¬ G.Adj w v₂`, `¬ G.Adj w v₀`), `G.Adj z w` forces `z ∉ {u, v₀, v₁, v₂, v₃, w, y}`.
     - **Case 2e** (`¬ G.Adj z v₀`): `{u, v₀, v₁, z, w, y}`.
     - Note `G.Adj z v₀` and `G.dist v₀ v₃ = 3` together imply `¬ G.Adj z v₃`.
     - **Case 2f** (`G.Adj z v₀`, `G.Adj w v₃`): `{u, v₀, z, w, v₃, y}`.
     - **Case 2g** (`G.Adj z v₀`, `¬ G.Adj w v₃`, `¬ G.Adj z v₂`): `{v₃, v₂, v₁, z, w, y}`.
     - **Case 2h** (`G.Adj z v₀`, `¬ G.Adj w v₃`, `G.Adj z v₂`): `{u, v₀, z, v₂, v₃, w}`.
  5. In every case `card_le_largestInducedTreeSize` gives `6 ≤ largestInducedTreeSize G`, proving `2 * 3 ≤ largestInducedTreeSize G`.

*(Computational checks performed in `work/wowii-conj-84/`: exhaustive check over the Graph Atlas `n ≤ 7`, targeted graph families up to `n = 21`, simulated annealing up to `n = 16`, and exhaustive 6/7/8/10-vertex forced-configuration checks all found 0 counterexamples to the full conjecture; `verify_9cases.py` verified all 9 induced trees in Step 5.)*

---

## 4. Mathlib / FormalConjecturesForMathlib Facts Needed

From `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`:
- `SimpleGraph.largestInducedTreeSize`
- `SimpleGraph.card_le_largestInducedTreeSize`
- `SimpleGraph.one_le_largestInducedTreeSize`
- `SimpleGraph.IsTree.induce_insert_of_unique_adj`
- `SimpleGraph.Walk.induce_support_isTree_of_length_eq_dist`

From `Mathlib.Combinatorics.SimpleGraph.Diam`:
- `SimpleGraph.exists_dist_eq_diam`
- `SimpleGraph.connected_iff_ediam_ne_top`
- `SimpleGraph.radius_le_ediam`
- `SimpleGraph.radius_le_eccent`
- `SimpleGraph.exists_edist_eq_eccent_of_finite`
- `SimpleGraph.radius_ne_zero_of_nontrivial`
- `SimpleGraph.radius_ne_top_iff`

From `Mathlib.Combinatorics.SimpleGraph.Metric`:
- `SimpleGraph.Connected.exists_path_of_dist`
- `SimpleGraph.Connected.exists_walk_length_eq_dist`
- `SimpleGraph.length_eq_dist_of_subwalk`
- `SimpleGraph.Connected.dist_triangle`
- `SimpleGraph.dist_eq_one_iff_adj`
- `SimpleGraph.dist_le`

From `Mathlib.Combinatorics.SimpleGraph.Finite` / `Acyclic`:
- `SimpleGraph.exists_minimal_degree_vertex`
- `SimpleGraph.degree_eq_one_iff_existsUnique_adj`
- `SimpleGraph.IsTree.of_subsingleton`

---

## 5. Honest Confidence It Formalizes in Under 2 Hours

**High**

All required metric, walk, degree, and induced-tree insertion lemmas already exist verbatim in Mathlib and `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`. The `δ ≥ 2` and `2 * rad - 1 ≤ diam` branches are ~20 lines each, and the `rad ≤ 3` branch reduces to two short length-3 path extractions plus 9 uniform applications of a small helper wrapping `IsTree.induce_insert_of_unique_adj`.

