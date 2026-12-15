# Lessons

Short, reusable notes from earlier rounds. Every round reads the end of this file.

## 2026-11-29 wowii-conj-84
- Peeling a fixed-length prefix directly from `G.exists_walk_length_eq_dist` with `G.dist_le` and `h.dist_triangle` yields exact prefix distances (`G.dist v₀ v₂ = 2`, `G.dist v₀ v₃ = 3`, `G.dist v₁ v₃ = 2`) in a few lines of `omega` without needing `IsSubwalk`.
- Wrapping `IsTree.induce_insert_of_unique_adj` in a paired `(IsTree ∧ s.card = n)` helper and a `isTree_pair` base lemma keeps multi-case small induced-tree constructions uniform and avoids repeated singleton membership boilerplate.

## 2026-11-29 avoiding-threshold-of-synchronizing-automata
- plan rejected by gemini: For n = 6 the best recorded avoiding threshold is 2n-3 = 9 (Ferens, Szykula, Vorel, MFCS 2021, https://doi.org/10.4230/LIPIcs.MFCS.2021.46; survey https://arxiv.org/abs/2608.24245 says 2n-3 is the bes

## 2026-11-29 degree-vs-sensitivity-exponent
- When the chosen sketch and the cross-check both say no claim, skip the Lean file rather than re-proving a known witness as 'partial': the house rules count an already-formalized result as not ours.
- The automatic dossier can miss the frontier Lean repo entirely (here exusiaiwei/degree-sensitivity-lean); search GitHub for the problem's distinctive terms before picking a claim.
- Before formalizing a small-case witness for a Tao optimization-constant problem, search GitHub for an existing Lean repo on that constant; the automatic dossier's keyword query can miss it (here exusiaiwei/degree-sensitivity-lean and rexmhall09/c37-degree7-sensitivity22).
- When the chosen sketch proposes no claim, do not write a Lean file restating an already-formalized result as 'CLAIM: partial'; report kind none instead.

## 2026-11-30 recursive-teaching-dimension
- For noncomputable ℕ-valued minima defined by sInf, prove `t ≤ f ↔ ∀ witness, t ≤ size` and `f ≤ size` helper lemmas first; sanity examples then reduce to `rw [helper]; revert c; decide` on small Fin types.
- Anonymous-constructor arguments to `Nat.sInf_le` / `le_csInf` can fail with 'expected type could not be determined' when the sInf is hidden behind a def; supply the membership with `show x ∈ {k / ...} from ⟨...⟩` or a named `have` for the Nonempty proof.
- To glue two copies of a set family, parameterize by two embeddings i j : X ↪ Y with disjoint ranges and prove each block lemma once, then get the other block from `union_comm`; `Finset.subset_map_iff` turns 'U inside a block' into `U = U'.map i` without toLeft/toRight.
- `decide` handles `Finset.Shatters` and bounded quantifiers over `Finset (Fin 4)` families of about 9 sets in seconds, so vcDim bounds can be proved by `Finset.sup_le` + `mem_shatterer` + `revert U; decide`.
- On this PC lake is not on PATH in Git Bash; prepend `$HOME/.elan/bin` before calling `lake env lean`.

## 2026-11-30 degree-vs-sensitivity-exponent (deep campaign 1)
- Before a long SAT run on a symmetric Boolean-function existence question, average over the symmetry group and solve the tiny LP/ILP in orbit counts: here it settled in seconds a case two solver runs left undecided, and its dual is a short certificate Lean can check.
- A kernel `decide` with ~1M steps can hold ~10 GB and the machine scheduler then suspends lean.exe; prune the computation (visit only supersets, carry the type as an accumulator), cut it into slices, and put `set_option Elab.async false` before them so slices are not checked in parallel.
- For bit-mask subset sums, `S &&& (2*y+b) = S ↔ S % 2 ≤ b ∧ S/2 &&& y = S/2` (via `Nat.testBit_and`, `Nat.eq_of_testBit_eq`) plus `∑ x < 2n = ∑ y < n, g(2y) + g(2y+1)` gives a clean induction for any low-bit-first recursion.

## 2026-11-30 turan-graph-property-sensitivity-conjecture
- For sanity examples about noncomputable graph definitions (fromEdgeSet/symmDiff flips), prove an adjacency characterisation lemma first (flip_adj) and close examples with `rw [flip_adj]; simp` or `decide` on the remaining Fin/Sym2 facts; `open Classical` in a `section Tests` lets you write `decide (G = ⊥)` as a test property.
- To show a labelled test is not isomorphism-invariant, use `SimpleGraph.Iso.map (Equiv.swap a b) G` and `SimpleGraph.map_adj` + `decide`; `simp [h1, h2] at this` may rewrite `this` into the negated hypothesis instead of closing the goal, so finish with `exact h2 (by simpa using this.symm)`.
- State small-case theorems with a single `sensitivity f := Finset.univ.sup (sensitivityAt f)` and a `le_sensitivity` lemma (`Finset.le_sup (f := ...) (Finset.mem_univ G)`); a combined `n ≤ 7` theorem then follows by `interval_cases n` from per-n certificate theorems.
- Patching a Python generator from a bash heredoc is fragile because of nested `\n` escapes; locate lines by a distinctive substring (startswith/in) rather than exact string equality, or use the Edit tool.
- When an LP certificate does not exist but the integer system is infeasible, look for a chain: float LP+rounding cascade, prune by LP duals, re-derive each kept step with an exact integer certificate, then drop steps greedily (16 -> 6 here). In Lean each step is one identity plus `box_lo`/`box_hi` (rounding), so the kernel cost is one pass per step.
