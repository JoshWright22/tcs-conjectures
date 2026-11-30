# Lessons

Short, reusable notes from earlier rounds. Every round reads the end of this file.

## 2026-11-29 wowii-conj-84
- Peeling a fixed-length prefix directly from `G.exists_walk_length_eq_dist` with `G.dist_le` and `h.dist_triangle` yields exact prefix distances (`G.dist v₀ v₂ = 2`, `G.dist v₀ v₃ = 3`, `G.dist v₁ v₃ = 2`) in a few lines of `omega` without needing `IsSubwalk`.
- Wrapping `IsTree.induce_insert_of_unique_adj` in a paired `(IsTree ∧ s.card = n)` helper and a `isTree_pair` base lemma keeps multi-case small induced-tree constructions uniform and avoids repeated singleton membership boilerplate.

## 2026-11-29 avoiding-threshold-of-synchronizing-automata
- plan rejected by gemini: For n = 6 the best recorded avoiding threshold is 2n-3 = 9 (Ferens, Szykula, Vorel, MFCS 2021, https://doi.org/10.4230/LIPIcs.MFCS.2021.46; survey https://arxiv.org/abs/2608.24245 says 2n-3 is the bes
