import Mathlib

/-!
# Recursive teaching dimension versus VC dimension (Simon–Zilles, COLT 2015 open problem)

The open problem asks whether some finite concept class has `RTD / VCD > 5/3`, or has
`VCD = 2` and `RTD = 4`.  **This file does not answer it.**  Everything here is PARTIAL.

What is proved (all checked by Lean, no `sorry`):

* `glue_pointed` (a reduction, valid for every `d`, `t` and every finite domain).  Let `F` be a
  family of nonempty concepts on `X` such that `F ∪ {∅}` has VC dimension at most `d` and every
  concept of `F` has teaching dimension at least `t` inside `F ∪ {∅}` (the empty concept itself
  may be easy to teach).  Then the class made of two disjoint copies of `F` on `X ⊕ X`
  (each concept of `F` placed in one block, empty on the other) has VC dimension at most `d`,
  best-case teaching dimension `TS_min` at least `t`, and hence `RTD` at least `t`.
  So a witness for the open problem only has to be "pointed": one concept may be exempt, on
  half the points.
* `glued_example`: the lemma applied to an explicit pointed class on 4 points gives a class on
  8 points with `VCD ≤ 2` and `RTD ≥ 3`.  This ratio 3/2 is below the known record 5/3
  (Chen, Cheng, Tang 2016) and is NOT new; it only shows that the hypotheses of the lemma can
  be met.

No class with ratio above 5/3 and no class with `VCD = 2`, `RTD = 4` is exhibited.

Concepts are finite subsets of the domain (a point is labelled 1 iff it is in the concept);
`Finset.vcDim` is Mathlib's VC dimension.
-/

namespace RecursiveTeachingDimension

open Finset

set_option linter.unusedSectionVars false

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- `S` is a teaching set for `c` in the class `𝒞`: every concept of `𝒞` that agrees with `c`
on `S` is `c`. -/
def IsTeachingSet (𝒞 : Finset (Finset X)) (c S : Finset X) : Prop :=
  ∀ c' ∈ 𝒞, c' ∩ S = c ∩ S → c' = c

instance (𝒞 : Finset (Finset X)) (c S : Finset X) : Decidable (IsTeachingSet 𝒞 c S) := by
  unfold IsTeachingSet; infer_instance

/-- Teaching dimension of `c` in `𝒞`: the least size of a teaching set for `c`. -/
noncomputable def TD (𝒞 : Finset (Finset X)) (c : Finset X) : ℕ :=
  sInf {k | ∃ S : Finset X, S.card = k ∧ IsTeachingSet 𝒞 c S}

/-- Best-case teaching dimension `TS_min`: the least teaching dimension of a concept of `𝒞`. -/
noncomputable def TSmin (𝒞 : Finset (Finset X)) : ℕ :=
  sInf {k | ∃ c ∈ 𝒞, TD 𝒞 c = k}

/-- `l = [c₁, …, c_N]` is a teaching plan of order `t`: every `cᵢ` has a teaching set of size at
most `t` in the class `{cᵢ, …, c_N}`. -/
def IsTeachingPlan (t : ℕ) : List (Finset X) → Prop
  | [] => True
  | c :: l => (∃ S : Finset X, S.card ≤ t ∧ IsTeachingSet (insert c l.toFinset) c S) ∧
      IsTeachingPlan t l

/-- Recursive teaching dimension (Zilles et al.; Definition 1 of Chen–Cheng–Tang 2016): the
least `t` such that the concepts of `𝒞` can be listed, each once, as a teaching plan of
order `t`. -/
noncomputable def RTD (𝒞 : Finset (Finset X)) : ℕ :=
  sInf {t | ∃ l : List (Finset X), l.Nodup ∧ l.toFinset = 𝒞 ∧ IsTeachingPlan t l}

/-! ## Basic facts -/

section basic
variable [Fintype X]

lemma isTeachingSet_univ (𝒞 : Finset (Finset X)) (c : Finset X) :
    IsTeachingSet 𝒞 c univ := by
  intro c' _ h; simpa using h

lemma le_TD_iff {𝒞 : Finset (Finset X)} {c : Finset X} {t : ℕ} :
    t ≤ TD 𝒞 c ↔ ∀ S, IsTeachingSet 𝒞 c S → t ≤ S.card := by
  constructor
  · intro h S hS
    exact h.trans (Nat.sInf_le ⟨S, rfl, hS⟩)
  · intro h
    refine le_csInf ⟨_, univ, rfl, isTeachingSet_univ 𝒞 c⟩ ?_
    rintro k ⟨S, rfl, hS⟩
    exact h S hS

lemma TD_le {𝒞 : Finset (Finset X)} {c S : Finset X} (hS : IsTeachingSet 𝒞 c S) :
    TD 𝒞 c ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma le_TSmin_iff {𝒞 : Finset (Finset X)} (h𝒞 : 𝒞.Nonempty) {t : ℕ} :
    t ≤ TSmin 𝒞 ↔ ∀ c ∈ 𝒞, t ≤ TD 𝒞 c := by
  constructor
  · intro h c hc
    exact h.trans (Nat.sInf_le ⟨c, hc, rfl⟩)
  · intro h
    obtain ⟨c, hc⟩ := h𝒞
    have hne : {k | ∃ c ∈ 𝒞, TD 𝒞 c = k}.Nonempty := ⟨TD 𝒞 c, c, hc, rfl⟩
    refine le_csInf hne ?_
    rintro k ⟨c', hc', rfl⟩
    exact h c' hc'

lemma TSmin_le {𝒞 : Finset (Finset X)} {c S : Finset X} (hc : c ∈ 𝒞)
    (hS : IsTeachingSet 𝒞 c S) : TSmin 𝒞 ≤ S.card :=
  le_trans (Nat.sInf_le (show TD 𝒞 c ∈ {k | ∃ c ∈ 𝒞, TD 𝒞 c = k} from ⟨c, hc, rfl⟩)) (TD_le hS)

lemma isTeachingPlan_univ_card : ∀ l : List (Finset X), IsTeachingPlan (Fintype.card X) l
  | [] => trivial
  | c :: l => ⟨⟨univ, by simp, isTeachingSet_univ _ c⟩, isTeachingPlan_univ_card l⟩

/-- The first concept of a teaching plan is taught in the whole class, so `TS_min ≤ RTD`. -/
lemma TSmin_le_RTD {𝒞 : Finset (Finset X)} (h𝒞 : 𝒞.Nonempty) : TSmin 𝒞 ≤ RTD 𝒞 := by
  refine le_csInf ⟨_, 𝒞.toList, 𝒞.nodup_toList, 𝒞.toList_toFinset,
    isTeachingPlan_univ_card _⟩ ?_
  rintro t ⟨l, -, rfl, hl⟩
  cases l with
  | nil => simp at h𝒞
  | cons c l =>
    obtain ⟨⟨S, hSt, hS⟩, -⟩ := hl
    have hc : c ∈ (c :: l).toFinset := by simp
    have hS' : IsTeachingSet (c :: l).toFinset c S := by simpa using hS
    exact (TSmin_le hc hS').trans hSt

lemma RTD_le {𝒞 : Finset (Finset X)} {t : ℕ} (l : List (Finset X)) (hn : l.Nodup)
    (hl : l.toFinset = 𝒞) (hp : IsTeachingPlan t l) : RTD 𝒞 ≤ t :=
  Nat.sInf_le ⟨l, hn, hl, hp⟩

end basic

/-! ## Sanity tests of the definitions -/

/-- The class `{∅, {0}, {1}, {2}}` on three points (empty concept plus singletons). -/
def singletons3 : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}}

/-- The empty concept needs all three points: teaching dimension 3. -/
example : TD singletons3 ∅ = 3 := by
  apply le_antisymm
  · exact TD_le (S := univ) (isTeachingSet_univ _ _)
  · rw [le_TD_iff]; decide

/-- A singleton is taught by its own point: teaching dimension 1. -/
example : TD singletons3 {0} = 1 := by
  apply le_antisymm
  · exact TD_le (S := {0}) (by decide)
  · rw [le_TD_iff]; decide

/-- Hence `TS_min = 1`. -/
example : TSmin singletons3 = 1 := by
  apply le_antisymm
  · exact TSmin_le (c := {0}) (S := {0}) (by decide) (by decide)
  · rw [le_TSmin_iff (by decide)]
    intro c hc
    rw [le_TD_iff]
    revert c
    decide

/-- The standard example (Chen–Cheng–Tang, introduction): teach the singletons first and the
empty concept last, so `RTD = 1` although the teaching dimension of `∅` is 3. -/
example : RTD singletons3 = 1 := by
  apply le_antisymm
  · refine RTD_le [{0}, {1}, {2}, ∅] (by decide) (by decide) ?_
    exact ⟨⟨{0}, by decide, by decide⟩, ⟨{1}, by decide, by decide⟩,
      ⟨{2}, by decide, by decide⟩, ⟨∅, by decide, by decide⟩, trivial⟩
  · refine le_trans ?_ (TSmin_le_RTD (by decide))
    rw [le_TSmin_iff (by decide)]
    intro c hc
    rw [le_TD_iff]
    revert c
    decide

/-- Its VC dimension is 1. -/
example : singletons3.vcDim = 1 := by decide

/-- The full power set on two points has VC dimension 2, and every concept needs both points. -/
example : (univ : Finset (Finset (Fin 2))).vcDim = 2 := by decide

example : TSmin (univ : Finset (Finset (Fin 2))) = 2 := by
  apply le_antisymm
  · exact TSmin_le (c := ∅) (S := univ) (by decide) (isTeachingSet_univ _ _)
  · rw [le_TSmin_iff (by decide)]
    intro c hc
    rw [le_TD_iff]
    revert c
    decide

/-! ## The gluing lemma -/

/-- Two copies of `F`, placed through two embeddings `i`, `j` of the domain. -/
def glueVia (i j : X ↪ Y) (F : Finset (Finset X)) : Finset (Finset Y) :=
  F.image (fun a => a.map i) ∪ F.image (fun a => a.map j)

/-- The glued class on `X ⊕ X`: each concept of `F` in the left block (empty on the right block),
and each concept of `F` in the right block (empty on the left block). -/
def glue (F : Finset (Finset X)) : Finset (Finset (X ⊕ X)) :=
  glueVia Function.Embedding.inl Function.Embedding.inr F

lemma glueVia_comm (i j : X ↪ Y) (F : Finset (Finset X)) :
    glueVia i j F = glueVia j i F := by
  unfold glueVia; rw [union_comm]

lemma map_inter_map_eq_empty {i j : X ↪ Y} (hij : ∀ x y, i x ≠ j y) (a b : Finset X) :
    a.map i ∩ b.map j = ∅ := by
  ext y
  simp only [mem_inter, mem_map, notMem_empty, iff_false, not_and]
  rintro ⟨x, -, rfl⟩ ⟨x', -, h⟩
  exact hij x x' h.symm

/-- A shattered set lying inside the `i`-block comes from a set shattered by `F ∪ {∅}`. -/
lemma shatters_block {i j : X ↪ Y} (hij : ∀ x y, i x ≠ j y) {F : Finset (Finset X)}
    {U : Finset X} (h : (glueVia i j F).Shatters (U.map i)) : (insert ∅ F).Shatters U := by
  intro s hs
  obtain ⟨g, hg, hgs⟩ := h (map_subset_map.2 hs)
  simp only [glueVia, mem_union, mem_image] at hg
  rcases hg with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨a, mem_insert_of_mem ha, ?_⟩
    rw [← map_inter] at hgs
    exact map_injective i hgs
  · rw [map_inter_map_eq_empty hij] at hgs
    refine ⟨∅, mem_insert_self _ _, ?_⟩
    have : s = ∅ := by
      have := hgs.symm
      simpa using this
    simp [this]

lemma card_le_of_shatters {i j : X ↪ Y} (hij : ∀ x y, i x ≠ j y) {F : Finset (Finset X)}
    {d : ℕ} (hd : (insert ∅ F).vcDim ≤ d) {U : Finset Y}
    (h : (glueVia i j F).Shatters U) : U.card ≤ d := by
  obtain ⟨g, hg, hgU⟩ := h (subset_refl U)
  have hUg : U ⊆ g := inter_eq_left.1 hgU
  simp only [glueVia, mem_union, mem_image] at hg
  rcases hg with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨U', -, rfl⟩ := subset_map_iff.1 hUg
    rw [card_map]
    exact (shatters_block hij h).card_le_vcDim.trans hd
  · obtain ⟨U', -, rfl⟩ := subset_map_iff.1 hUg
    rw [card_map]
    rw [glueVia_comm] at h
    exact (shatters_block (fun x y => (hij y x).symm) h).card_le_vcDim.trans hd

lemma vcDim_glueVia_le {i j : X ↪ Y} (hij : ∀ x y, i x ≠ j y) {F : Finset (Finset X)}
    {d : ℕ} (hd : (insert ∅ F).vcDim ≤ d) : (glueVia i j F).vcDim ≤ d := by
  unfold vcDim
  refine Finset.sup_le fun U hU => ?_
  exact card_le_of_shatters hij hd (mem_shatterer.1 hU)

/-- Teaching a concept of the `i`-block inside the glued class needs at least `t` points. -/
lemma card_teachingSet_block [Fintype X] {i j : X ↪ Y} (hij : ∀ x y, i x ≠ j y)
    {F : Finset (Finset X)} (h0 : ∅ ∉ F) {t : ℕ}
    (ht : ∀ a ∈ F, t ≤ TD (insert ∅ F) a) {a : Finset X} (ha : a ∈ F) {T : Finset Y}
    (hT : IsTeachingSet (glueVia i j F) (a.map i) T) : t ≤ T.card := by
  classical
  -- the part of `T` in the `i`-block, pulled back to `X`
  set T1 : Finset X := univ.filter (fun x => i x ∈ T) with hT1
  have hT1map : T1.map i ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact (mem_filter.1 hx).2
  -- agreement on `T1` lifts to agreement on `T` for concepts of the `i`-block
  have lift : ∀ a' : Finset X, a' ∩ T1 = a ∩ T1 → a'.map i ∩ T = a.map i ∩ T := by
    intro a' h
    ext y
    simp only [mem_inter, mem_map]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have : x ∈ a' ∩ T1 := mem_inter.2 ⟨hx, mem_filter.2 ⟨mem_univ _, hy⟩⟩
      rw [h] at this
      exact ⟨⟨x, (mem_inter.1 this).1, rfl⟩, hy⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have : x ∈ a ∩ T1 := mem_inter.2 ⟨hx, mem_filter.2 ⟨mem_univ _, hy⟩⟩
      rw [← h] at this
      exact ⟨⟨x, (mem_inter.1 this).1, rfl⟩, hy⟩
  have teachF : ∀ a' ∈ F, a' ∩ T1 = a ∩ T1 → a' = a := by
    intro a' ha' h
    have hmem : a'.map i ∈ glueVia i j F :=
      mem_union_left _ (mem_image.2 ⟨a', ha', rfl⟩)
    exact map_injective i (hT _ hmem (lift a' h))
  have hane : a.Nonempty := nonempty_iff_ne_empty.2 (fun h => h0 (h ▸ ha))
  have hcardT1 : T1.card ≤ T.card := by
    rw [← card_map i]; exact card_le_card hT1map
  by_cases hcase : a ∩ T1 = ∅
  · -- `T1` uses zeros of `a` only; then `T` must hit the copy of `a` in the `j`-block
    have hjne : a.map j ≠ a.map i := by
      intro h
      obtain ⟨x, hx⟩ := hane
      have : j x ∈ a.map i := h ▸ mem_map_of_mem j hx
      obtain ⟨x', -, hx'⟩ := mem_map.1 this
      exact hij x' x hx'
    have hmem : a.map j ∈ glueVia i j F :=
      mem_union_right _ (mem_image.2 ⟨a, ha, rfl⟩)
    have hne : a.map j ∩ T ≠ a.map i ∩ T := fun h => hjne (hT _ hmem h)
    have hi0 : a.map i ∩ T = ∅ := by
      have := lift ∅ (by simpa using hcase.symm)
      simpa using this.symm
    rw [hi0] at hne
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨hyj, hyT⟩ := mem_inter.1 hy
    obtain ⟨x, hxa, rfl⟩ := mem_map.1 hyj
    -- `insert x T1` teaches `a` in `F ∪ {∅}`
    have hteach : IsTeachingSet (insert ∅ F) a (insert x T1) := by
      intro a' ha' h
      rcases mem_insert.1 ha' with rfl | ha'F
      · exfalso
        have : x ∈ a ∩ insert x T1 := mem_inter.2 ⟨hxa, mem_insert_self _ _⟩
        rw [← h] at this
        simp at this
      · refine teachF a' ha'F ?_
        ext z
        have hz := congrArg (fun s => z ∈ s) h
        simp only [mem_inter, mem_insert, eq_iff_iff] at hz ⊢
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨(hz.1 ⟨h1, Or.inr h2⟩).1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨(hz.2 ⟨h1, Or.inr h2⟩).1, h2⟩
    have h1 := le_TD_iff.1 (ht a ha) _ hteach
    -- `j x ∈ T` is not in the image of `T1`, so `|T1| + 1 ≤ |T|`
    have hjx : j x ∉ T1.map i := by
      intro h
      obtain ⟨x', -, hx'⟩ := mem_map.1 h
      exact hij x' x hx'
    have h2 : (insert (j x) (T1.map i)).card ≤ T.card :=
      card_le_card (insert_subset hyT hT1map)
    rw [card_insert_of_notMem hjx, card_map] at h2
    exact h1.trans ((card_insert_le _ _).trans h2)
  · -- `T1` sees a point of `a`, so it already excludes the empty concept
    have hteach : IsTeachingSet (insert ∅ F) a T1 := by
      intro a' ha' h
      rcases mem_insert.1 ha' with rfl | ha'F
      · exfalso; apply hcase; simpa using h.symm
      · exact teachF a' ha'F h
    exact (le_TD_iff.1 (ht a ha) _ hteach).trans hcardT1

lemma le_TSmin_glueVia [Fintype X] [Fintype Y] {i j : X ↪ Y} (hij : ∀ x y, i x ≠ j y)
    {F : Finset (Finset X)} (hF : F.Nonempty) (h0 : ∅ ∉ F) {t : ℕ}
    (ht : ∀ a ∈ F, t ≤ TD (insert ∅ F) a) : t ≤ TSmin (glueVia i j F) := by
  have hne : (glueVia i j F).Nonempty := by
    obtain ⟨a, ha⟩ := hF
    exact ⟨a.map i, mem_union_left _ (mem_image.2 ⟨a, ha, rfl⟩)⟩
  rw [le_TSmin_iff hne]
  intro g hg
  rw [le_TD_iff]
  intro T hT
  simp only [glueVia, mem_union, mem_image] at hg
  rcases hg with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact card_teachingSet_block hij h0 ht ha hT
  · rw [glueVia_comm] at hT
    exact card_teachingSet_block (fun x y => (hij y x).symm) h0 ht hb hT

-- CLAIM: partial
/-- **Gluing lemma for pointed classes** (a reduction; it does not settle the open problem).
If `F` is a nonempty family of nonempty concepts on a finite domain `X`, the class `F ∪ {∅}` has
VC dimension at most `d`, and every concept of `F` has teaching dimension at least `t` in
`F ∪ {∅}`, then the glued class on `X ⊕ X` has VC dimension at most `d`, `TS_min` at least `t`
and recursive teaching dimension at least `t`. -/
theorem glue_pointed [Fintype X] (F : Finset (Finset X)) (hF : F.Nonempty) (h0 : ∅ ∉ F)
    (d t : ℕ) (hd : (insert ∅ F).vcDim ≤ d) (ht : ∀ a ∈ F, t ≤ TD (insert ∅ F) a) :
    (glue F).vcDim ≤ d ∧ t ≤ TSmin (glue F) ∧ t ≤ RTD (glue F) := by
  have hij : ∀ x y : X, (Function.Embedding.inl : X ↪ X ⊕ X) x ≠
      (Function.Embedding.inr : X ↪ X ⊕ X) y := by
    intro x y; simp
  have h2 : t ≤ TSmin (glue F) := le_TSmin_glueVia hij hF h0 ht
  have hne : (glue F).Nonempty := by
    obtain ⟨a, ha⟩ := hF
    exact ⟨a.map _, mem_union_left _ (mem_image.2 ⟨a, ha, rfl⟩)⟩
  exact ⟨vcDim_glueVia_le hij hd, h2, h2.trans (TSmin_le_RTD hne)⟩

/-! ## A pointed class on 4 points -/

/-- A pointed class on four points: the eight concepts
`0011, 0110, 0111, 1001, 1011, 1100, 1101, 1110` (as sets of positions). -/
def pointed4 : Finset (Finset (Fin 4)) :=
  {{2, 3}, {1, 2}, {1, 2, 3}, {0, 3}, {0, 2, 3}, {0, 1}, {0, 1, 3}, {0, 1, 2}}

lemma pointed4_vcDim : (insert ∅ pointed4).vcDim ≤ 2 := by
  unfold vcDim
  refine Finset.sup_le fun U hU => ?_
  rw [mem_shatterer] at hU
  revert U
  decide

lemma pointed4_TD : ∀ a ∈ pointed4, 3 ≤ TD (insert ∅ pointed4) a := by
  intro a ha
  rw [le_TD_iff]
  revert a
  decide

-- CLAIM: partial
/-- The gluing lemma applied to `pointed4`: a class on 8 points with VC dimension at most 2 and
recursive teaching dimension at least 3.  (Ratio 3/2; classes with this ratio were already
known, so this instance is an illustration and not a new bound.) -/
theorem glued_example : (glue pointed4).vcDim ≤ 2 ∧ 3 ≤ RTD (glue pointed4) := by
  obtain ⟨h1, -, h3⟩ := glue_pointed pointed4 (by decide) (by decide) 2 3
    pointed4_vcDim pointed4_TD
  exact ⟨h1, h3⟩

end RecursiveTeachingDimension
