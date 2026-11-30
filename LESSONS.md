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
