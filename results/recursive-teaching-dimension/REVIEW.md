# Reviews

Every review the round ran, in order. A failed model call is recorded as no vote.

## check · Gemini 4 Hydrogen

I reviewed [sketch-claude.md](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/sketch-claude.md) against the source problem ([Simon15b.pdf](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/Simon15b.pdf)), the literature in the dossier ([cct2016_nips.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/cct2016_nips.txt), [hu2017.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/hu2017.txt), [rstation_paper1.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/rstation_paper1.txt), [tsmin-census-v1-clean.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/tsmin-census-v1-clean.txt)), and the code/logs in `work/recursive-teaching-dimension/`.

### Assessment

The lead's main conclusion—**nothing new is provable in Lean this round**—is **sound**:
- **Problem & frontier accuracy:** The targets (`RTD/VCD > 5/3` or `VCD = 2, RTD = 4`, or improving `RTD <= 6` for `VCD = 2`) match [Simon15b.pdf](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/Simon15b.pdf), [cct2016_nips.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/cct2016_nips.txt), and [hu2017.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/hu2017.txt), and the sketch properly avoids duplicating the Nov 2026 `f(3,6) = 2` result ([rstation_paper1.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/rstation_paper1.txt)) and the `n <= 5` census ([tsmin-census-v1-clean.txt](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/tsmin-census-v1-clean.txt)).
- **Witness & solver verification:** Independent checks with [rtd_tools.py](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/rtd_tools.py) confirm `found4_n12_d3_t5_rc_w0-3.txt` (`|C|=112`), `found4_n22_d3_t5_rc_w3.txt` (`|C|=330`), and `found4_n24_d3_t5_rc_w3.txt` (`|C|=360`) all have `VCD = 3, TS_min = 5` (ratio `5/3`, not exceeding it); all 6 `pointed_*.txt` files glue to `VCD = 2, TS_min = 3, RTD = 3`; the `(2,4)` pointed exclusions (`cyc` `m = 6..12`, `triv` `m = 5, 6`) and `thick_search.py 6 2 3 thick` (`UNSAT`, `12.4s`) reproduce cleanly.
- **VCD-2 upper bound argument (Section 3d):** The minimal 4-cell reduction to the rigid bijection `y_p <-> p` is valid, and it is genuinely blocked where stated.

### Minor gaps / notes to record

1. **Missing nonemptiness hypothesis (and redundant condition) in Section 3b:**
   - The definition *"Call F, a set of nonzero words in {0,1}^m, a pointed (d,t)-class if..."* omits **`F` nonempty**. For `F = ∅`, all three conditions hold vacuously (`VCD({0}) = 0 <= d`), whereas `G = ∅` has `TS_min(G) = 0 < t` for `t >= 1` (`lazy5.py` lines 178–179 *do* enforce `F` nonempty).
   - Conversely, when `F` is nonempty and consists of nonzero words, the third condition `z(a) + tau(F) >= t` is **automatically implied** by the second condition: adding one coordinate `i` with `a_i = 1` to a zero-only separator `T_1` of `a` in `F` separates `a` from `0` too, so `z(a) + 1 >= TD(a; F ∪ {0}) >= t`, while `tau(F) >= 1` because every `b ∈ F` is nonzero; hence `z(a) + tau(F) >= (t - 1) + 1 = t`. This explains why [lazy5.py](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/lazy5.py) still gives valid glued classes without encoding `z(a) + tau(F) >= t`.
2. **Phrasing in Section 3d:** *"concepts with two coordinates of Y flipped all share one Z-pattern"* holds **per fixed pair** `{y_u, y_v} ⊆ Y` (shattering `{y_u, y_v, s}` or `{y_u, y_v, t}` forbids both patterns of `{0,1}^2 \ {u, v}` from occurring together when `y_u, y_v` are flipped), rather than one single `Z`-pattern across all six pairs.
3. **JSON `kind` field:** As noted in Section 2 of [sketch-claude.md](file:///C:/Users/awsom/Projects/lean-conjectures/work/recursive-teaching-dimension/sketch-claude.md), there is no claim to formalize in Lean this round.

```json
{"verdict": "sound", "fatal_flaw": "", "plan": "No Lean formalization should be written this round because no class beating RTD/VCD > 5/3 or achieving (VCD=2, RTD=4) was found and the VCD <= 2 upper bound remains open at the rigid 4-cell case. If a future deep search using lazy5.py (with small symmetry groups such as cyc2/cyc3/cyc4) or lazy4.py discovers a valid witness F, formalize the finite concept class and verify VCD(G) <= d and TS_min(G) >= t (either directly on G by decide if small enough, or by proving the pointed gluing lemma in Lean over Finset/Fintype on Fin m -> Bool with the explicit F.Nonempty hypothesis—noting z(a) + tau(F) >= t follows automatically from TD(a; F ∪ {0}) >= t and F.Nonempty—and checking the three pointed conditions on F by kernel reduction)."}
```

## faithful · fresh-claude

All scratch checks passed. Both theorems state what their docstrings say and are honestly labelled partial, but neither makes progress on the open problem itself.

**Scratch run** (`work/recursive-teaching-dimension/review_stmt_scratch.lean`, run with `lake env lean`, no errors, about 50 s):
- **Sizes:** `pointed4` has 8 concepts and `glue pointed4` has 16; the empty concept is in neither.
- **VC dimension is tight:** `insert ∅ pointed4` shatters `{0,1}` and `glue pointed4` shatters `{inl 0, inl 1}`, so both have VC dimension exactly 2.
- **RTD on standard cases:** the empty class gives 0, a one-concept class gives 0, and the power set on 2 points gives 2. The file's own tests already cover the singletons-plus-empty class (RTD 1, TD of ∅ 3, VCD 1).
- **Hypotheses are not vacuous:** `glued_example` instantiates them all at once, and the teaching-dimension hypothesis fails at `t = 4` for `pointed4` (`{0,1,2}` has TD ≤ 3), so `t = 3` is a real bound.
- **Axioms:** both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Definitions:** `IsTeachingSet`, `TD`, `TSmin` and `RTD` (least order of a duplicate-free teaching plan listing the whole class) match the standard definitions, and `Finset.vcDim` is Mathlib's.

**Caveats:**
- I did not re-fetch the paper; the comparison uses the problem statement as given in the task and the standard definitions.
- `glue_pointed` is a reduction lemma, not a special case of the open problem.
- `glued_example` gives VCD ≤ 2 and RTD ≥ 3, ratio 3/2, which is below the known 5/3 record and not new. The file says so itself.
- `glued_example` states `vcDim ≤ 2` and `3 ≤ RTD`, not equalities. The VC dimension is exactly 2 by my check; I did not check an upper bound on its RTD.

```json
{"faithful": true, "label": "partial", "describe": "Proves a gluing lemma: if a family F of nonempty concepts has VC dimension at most d together with the empty concept, and every concept of F has teaching dimension at least t in that class, then two disjoint copies of F form a class with VC dimension at most d and recursive teaching dimension at least t; an explicit 8-point instance gives VCD ≤ 2 and RTD ≥ 3 (ratio 3/2, already known), so the open problem is not answered.", "issues": "Scratch file work/recursive-teaching-dimension/review_stmt_scratch.lean ran clean under lake env lean; all checks passed, none failed. Passed: pointed4 has 8 concepts, glue pointed4 has 16, empty concept in neither; insert ∅ pointed4 and glue pointed4 each shatter a 2-set so VC dimension is exactly 2; RTD is 0 on the empty class, 0 on a one-concept class, 2 on the power set of 2 points; the TD hypothesis fails at t=4 for pointed4 so t=3 is not vacuous; axioms are only propext, Classical.choice, Quot.sound. Definitions of teaching set, TD, TSmin and RTD (least order of a duplicate-free teaching plan) match the standard ones. Caveats: the paper was not re-fetched, comparison used the problem statement given in the task; glue_pointed is a reduction lemma rather than a special case of the open problem; glued_example only reaches ratio 3/2, below the known 5/3, and is not new (the file says so); it states vcDim ≤ 2 and 3 ≤ RTD rather than equalities, and no upper bound on its RTD was checked. No class with RTD/VCD > 5/3 or with VCD = 2 and RTD = 4 is exhibited."}
```

## faithful · Gemini 4 Hydrogen

The statement review for [RecursiveTeachingDimension.lean](file:///C:/Users/awsom/Projects/lean-conjectures/LeanConjectures/RecursiveTeachingDimension.lean) is complete. Both `py -3.12 scripts/verify.py LeanConjectures/RecursiveTeachingDimension.lean` (`VERIFIED`) and the independent check file [review_rtd_stmt.lean](file:///C:/Users/awsom/Projects/lean-conjectures/work/review_rtd_stmt.lean) (`lake env lean work/review_rtd_stmt.lean`, exit code 0) passed.

### Findings

1. **Claim faithfulness and labels (`partial`)**:
   - `RecursiveTeachingDimension.glue_pointed` proves a valid partial reduction: for any finite domain `X` (`[Fintype X]`), nonempty `F : Finset (Finset X)` with `∅ ∉ F`, and `d t : ℕ` with `(insert ∅ F).vcDim ≤ d` and `∀ a ∈ F, t ≤ TD (insert ∅ F) a`, the disjoint-copy class `glue F` on `X ⊕ X` satisfies `(glue F).vcDim ≤ d ∧ t ≤ TSmin (glue F) ∧ t ≤ RTD (glue F)`.
   - `RecursiveTeachingDimension.glued_example` proves `(glue pointed4).vcDim ≤ 2 ∧ 3 ≤ RTD (glue pointed4)` on an 8-point domain (`Fin 4 ⊕ Fin 4`), demonstrating non-vacuity and reaching ratio `3/2` (not exceeding `5/3` or attaining `(VCD, RTD) = (2, 4)`). Both theorems are appropriately labelled `partial`.

2. **Definitions and non-vacuity checks** (verified via `lake env lean work/review_rtd_stmt.lean`):
   - `IsTeachingSet`, `TD`, `TSmin`, `IsTeachingPlan`, `RTD`, and `Finset.vcDim` match standard finite concept-class definitions (sequential single-concept removal in `IsTeachingPlan` is equivalent to batch minimum-TD removal because teaching sets persist under shrinking subclasses).
   - **Small-case checks passed**: `∅` (`vcDim = 0`, `RTD = 0`), `{∅}` (`vcDim = 0`, `TD = 0`, `TSmin = 0`, `RTD = 0`), `nestedClass = {∅, {3}, {0, 3}, {1, 3}, {0, 1, 3}}` (`vcDim = 2`, `TSmin = 1`, `RTD = 2`), `(insert ∅ pointed4).vcDim = 2`, `TD (insert ∅ pointed4) ∅ = 2`, `∀ a ∈ pointed4, TD (insert ∅ pointed4) a = 3`, `(glue pointed4).vcDim = 2`, `TSmin (glue pointed4) = 3`, `RTD (glue pointed4) = 3`, and simultaneous hypothesis satisfaction on `singleton1 = {{0}}` (`d = 1, t = 1`, giving `vcDim = 1`, `TSmin = 1`, `RTD = 1`). No checks failed.

{"faithful": true, "label": "partial", "describe": "Proves a gluing reduction turning any pointed concept class whose nonempty concepts all have teaching dimension at least t into a class of the same VC dimension and recursive teaching dimension at least t, and applies it to an 8-point class with VC dimension 2 and recursive teaching dimension 3.", "issues": "All scratch checks in work/review_rtd_stmt.lean passed with exit code 0 under lake env lean (verified empty/singleton classes, TSmin < RTD on nestedClass, exact values vcDim=2 and TD=2/3 on insert empty pointed4, exact values vcDim=2, TSmin=3, RTD=3 on glue pointed4, and simultaneous satisfiability of glue_pointed hypotheses on singleton1 and pointed4); no failures or definition mismatches."}

## faithful-fresh · Claude Fable 5.2 (fresh session, no round context)

All scratch checks passed. Both theorems state what their docstrings say and are honestly labelled partial, but neither makes progress on the open problem itself.

**Scratch run** (`work/recursive-teaching-dimension/review_stmt_scratch.lean`, run with `lake env lean`, no errors, about 50 s):
- **Sizes:** `pointed4` has 8 concepts and `glue pointed4` has 16; the empty concept is in neither.
- **VC dimension is tight:** `insert ∅ pointed4` shatters `{0,1}` and `glue pointed4` shatters `{inl 0, inl 1}`, so both have VC dimension exactly 2.
- **RTD on standard cases:** the empty class gives 0, a one-concept class gives 0, and the power set on 2 points gives 2. The file's own tests already cover the singletons-plus-empty class (RTD 1, TD of ∅ 3, VCD 1).
- **Hypotheses are not vacuous:** `glued_example` instantiates them all at once, and the teaching-dimension hypothesis fails at `t = 4` for `pointed4` (`{0,1,2}` has TD ≤ 3), so `t = 3` is a real bound.
- **Axioms:** both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

**Definitions:** `IsTeachingSet`, `TD`, `TSmin` and `RTD` (least order of a duplicate-free teaching plan listing the whole class) match the standard definitions, and `Finset.vcDim` is Mathlib's.

**Caveats:**
- I did not re-fetch the paper; the comparison uses the problem statement as given in the task and the standard definitions.
- `glue_pointed` is a reduction lemma, not a special case of the open problem.
- `glued_example` gives VCD ≤ 2 and RTD ≥ 3, ratio 3/2, which is below the known 5/3 record and not new. The file says so itself.
- `glued_example` states `vcDim ≤ 2` and `3 ≤ RTD`, not equalities. The VC dimension is exactly 2 by my check; I did not check an upper bound on its RTD.

```json
{"faithful": true, "label": "partial", "describe": "Proves a gluing lemma: if a family F of nonempty concepts has VC dimension at most d together with the empty concept, and every concept of F has teaching dimension at least t in that class, then two disjoint copies of F form a class with VC dimension at most d and recursive teaching dimension at least t; an explicit 8-point instance gives VCD ≤ 2 and RTD ≥ 3 (ratio 3/2, already known), so the open problem is not answered.", "issues": "Scratch file work/recursive-teaching-dimension/review_stmt_scratch.lean ran clean under lake env lean; all checks passed, none failed. Passed: pointed4 has 8 concepts, glue pointed4 has 16, empty concept in neither; insert ∅ pointed4 and glue pointed4 each shatter a 2-set so VC dimension is exactly 2; RTD is 0 on the empty class, 0 on a one-concept class, 2 on the power set of 2 points; the TD hypothesis fails at t=4 for pointed4 so t=3 is not vacuous; axioms are only propext, Classical.choice, Quot.sound. Definitions of teaching set, TD, TSmin and RTD (least order of a duplicate-free teaching plan) match the standard ones. Caveats: the paper was not re-fetched, comparison used the problem statement given in the task; glue_pointed is a reduction lemma rather than a special case of the open problem; glued_example only reaches ratio 3/2, below the known 5/3, and is not new (the file says so); it states vcDim ≤ 2 and 3 ≤ RTD rather than equalities, and no upper bound on its RTD was checked. No class with RTD/VCD > 5/3 or with VCD = 2 and RTD = 4 is exhibited."}
```
