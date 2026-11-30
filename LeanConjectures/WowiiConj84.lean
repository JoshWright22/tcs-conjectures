import FormalConjectures.WrittenOnTheWallII.GraphConjecture84

/-!
# Partial proof of Written on the Wall II - Conjecture 84

This file proves a partial result (`WowiiConj84.conjecture84_partial`) for WOWII Conjecture 84
(`WrittenOnTheWallII.GraphConjecture84.conjecture84`), which states that for every simple connected
graph `G` on a finite nontrivial vertex set with `0 < G.minDegree`,
`2 * rad(G) / δ(G) ≤ tree(G)`.

Specifically, we prove the inequality whenever at least one of the following holds:
1. `2 ≤ G.minDegree` (the `δ ≥ 2` regime, via the diametral-path bound `rad(G) ≤ diam(G) < tree(G)`),
2. `2 * G.radius.toNat - 1 ≤ G.diam` (covering `δ(G) = 1` whenever `diam(G) ≥ 2·rad(G) - 1`,
   including all trees), or
3. `G.radius.toNat ≤ 3` (settling the `δ(G) = 1` case for radii `1`, `2`, and `3` via explicit
   induced-tree constructions, using a 9-case analysis on two length-3 shortest-path prefixes when
   `rad(G) = 3`).

The remaining open case of the conjecture is `G.minDegree = 1` with `4 ≤ G.radius.toNat` and
`G.diam < 2 * G.radius.toNat - 1`.
-/

namespace WowiiConj84

open SimpleGraph

section Helpers

private lemma diam_add_one_le_largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (G : SimpleGraph α) (h : G.Connected) :
    G.diam + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := h.exists_path_of_dist u v
  have hT : (G.induce (p.support.toFinset : Set α)).IsTree :=
    Walk.induce_support_isTree_of_length_eq_dist p hp_len
  have hcard : p.support.toFinset.card = G.diam + 1 := by
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, p.length_support, hp_len, huv]
  exact hcard ▸ card_le_largestInducedTreeSize hT

private lemma radius_toNat_le_diam {α : Type*} [Fintype α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected) :
    G.radius.toNat ≤ G.diam :=
  ENat.toNat_le_toNat G.radius_le_ediam (connected_iff_ediam_ne_top.mp h)

private lemma exists_dist_le_eccent_vertex {α : Type*} [Fintype α]
    (G : SimpleGraph α) (h : G.Connected) (v : α) :
    ∃ x : α, G.radius.toNat ≤ G.dist v x := by
  obtain ⟨x, hx⟩ := G.exists_edist_eq_eccent_of_finite v
  have htop : G.edist v x ≠ ⊤ := edist_ne_top_iff_reachable.mpr (h v x)
  refine ⟨x, ?_⟩
  have hle : G.radius ≤ G.edist v x := G.radius_le_eccent.trans_eq hx.symm
  exact ENat.toNat_le_toNat hle htop

private lemma exists_dist_two_prefix {α : Type*} [Fintype α]
    (G : SimpleGraph α) (h : G.Connected) (hr : 2 ≤ G.radius.toNat) (v₀ : α) :
    ∃ v₁ v₂ : α, G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.dist v₀ v₂ = 2 := by
  obtain ⟨x, hx⟩ := exists_dist_le_eccent_vertex G h v₀
  have h2x : 2 ≤ G.dist v₀ x := hr.trans hx
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v₀ x
  cases p with
  | nil => simp at h2x hp
  | @cons _ v₁ _ h01 p₁ =>
    cases p₁ with
    | nil => simp at hp; omega
    | @cons _ v₂ _ h12 q =>
      have h02_le : G.dist v₀ v₂ ≤ 2 :=
        G.dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
      have h2x_le : G.dist v₂ x ≤ q.length := G.dist_le q
      have htri : G.dist v₀ x ≤ G.dist v₀ v₂ + G.dist v₂ x := h.dist_triangle
      simp only [Walk.length_cons] at hp
      refine ⟨v₁, v₂, h01, h12, ?_⟩
      omega

private lemma exists_dist_three_prefix {α : Type*} [Fintype α]
    (G : SimpleGraph α) (h : G.Connected) (hr : 3 ≤ G.radius.toNat) (v₀ : α) :
    ∃ v₁ v₂ v₃ : α,
      G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧
      G.dist v₀ v₂ = 2 ∧ G.dist v₁ v₃ = 2 ∧ G.dist v₀ v₃ = 3 := by
  obtain ⟨x, hx⟩ := exists_dist_le_eccent_vertex G h v₀
  have h3x : 3 ≤ G.dist v₀ x := hr.trans hx
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v₀ x
  cases p with
  | nil => simp at h3x hp
  | @cons _ v₁ _ h01 p₁ =>
    cases p₁ with
    | nil => simp at hp; omega
    | @cons _ v₂ _ h12 p₂ =>
      cases p₂ with
      | nil => simp at hp; omega
      | @cons _ v₃ _ h23 q =>
        have h03_le : G.dist v₀ v₃ ≤ 3 :=
          G.dist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))
        have h02_le : G.dist v₀ v₂ ≤ 2 :=
          G.dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
        have h13_le : G.dist v₁ v₃ ≤ 2 :=
          G.dist_le (Walk.cons h12 (Walk.cons h23 Walk.nil))
        have h3x_le : G.dist v₃ x ≤ q.length := G.dist_le q
        have htri1 : G.dist v₀ x ≤ G.dist v₀ v₃ + G.dist v₃ x := h.dist_triangle
        have htri2 : G.dist v₀ v₃ ≤ G.dist v₀ v₂ + G.dist v₂ v₃ := h.dist_triangle
        have htri3 : G.dist v₀ v₃ ≤ G.dist v₀ v₁ + G.dist v₁ v₃ := h.dist_triangle
        have h01_d : G.dist v₀ v₁ = 1 := dist_eq_one_iff_adj.mpr h01
        have h23_d : G.dist v₂ v₃ = 1 := dist_eq_one_iff_adj.mpr h23
        simp only [Walk.length_cons] at hp
        refine ⟨v₁, v₂, v₃, h01, h12, h23, ?_, ?_, ?_⟩ <;> omega

private lemma isTree_singleton {α : Type*} (G : SimpleGraph α) (a : α) :
    (G.induce (({a} : Finset α) : Set α)).IsTree ∧ ({a} : Finset α).card = 1 := by
  have hT : (G.induce (({a} : Finset α) : Set α)).IsTree := by
    have hset : (({a} : Finset α) : Set α) = {a} := by simp
    rw [hset]
    let : Nonempty ↥({a} : Set α) := ⟨⟨a, by simp⟩⟩
    let : Subsingleton ↥({a} : Set α) := ⟨fun x y => by
      apply Subtype.ext
      have hx : (x : α) = a := Set.mem_singleton_iff.mp x.property
      have hy : (y : α) = a := Set.mem_singleton_iff.mp y.property
      exact hx.trans hy.symm⟩
    exact IsTree.of_subsingleton
  exact ⟨hT, Finset.card_singleton a⟩

private lemma isTree_insert_card {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {s : Finset α} {n : ℕ} {z a : α}
    (h : (G.induce (s : Set α)).IsTree ∧ s.card = n)
    (hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a)
    (huniq : ∀ ⦃b : α⦄, b ∈ s → G.Adj z b → b = a) :
    (G.induce ((insert z s : Finset α) : Set α)).IsTree ∧ (insert z s).card = n + 1 :=
  ⟨h.1.induce_insert_of_unique_adj hz ha hza huniq,
    by rw [Finset.card_insert_of_notMem hz, h.2]⟩

private lemma isTree_pair {α : Type*} [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) :
    (G.induce (({a, b} : Finset α) : Set α)).IsTree ∧ ({a, b} : Finset α).card = 2 :=
  isTree_insert_card (isTree_singleton G b) (by simp [hab.ne]) (by simp) hab (by
    rintro c hc _; simp only [Finset.mem_singleton] at hc; exact hc)

private lemma ne_of_dist_eq_two {α : Type*} {G : SimpleGraph α} {a b : α}
    (h : G.dist a b = 2) : a ≠ b := by
  rintro rfl; simp at h

private lemma not_adj_of_dist_eq_two {α : Type*} {G : SimpleGraph α} {a b : α}
    (h : G.dist a b = 2) : ¬ G.Adj a b := by
  intro hadj
  rw [← dist_eq_one_iff_adj] at hadj
  omega

private lemma ne_of_dist_eq_three {α : Type*} {G : SimpleGraph α} {a b : α}
    (h : G.dist a b = 3) : a ≠ b := by
  rintro rfl; simp at h

private lemma not_adj_of_dist_eq_three {α : Type*} {G : SimpleGraph α} {a b : α}
    (h : G.dist a b = 3) : ¬ G.Adj a b := by
  intro hadj
  rw [← dist_eq_one_iff_adj] at hadj
  omega

private lemma rad_eq_three_six_le_tree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : G.Connected) (hr3 : 3 ≤ G.radius.toNat)
    {u v₀ : α} (huv₀ : G.Adj u v₀) (huniq_u : ∀ w : α, G.Adj u w → w = v₀) :
    6 ≤ largestInducedTreeSize G := by
  obtain ⟨v₁, v₂, v₃, h01, h12, h23, hd02, hd13, hd03⟩ :=
    exists_dist_three_prefix G h hr3 v₀
  obtain ⟨z, w, y, h1z, hzw, hwy, hd1w, hdzy, hd1y⟩ :=
    exists_dist_three_prefix G h hr3 v₁
  -- Basic distinctness and non-adjacency among {u, v₀, v₁, v₂, v₃}
  have huv₀_ne : u ≠ v₀ := huv₀.ne
  have hv₀₁_ne : v₀ ≠ v₁ := h01.ne
  have hv₁₂_ne : v₁ ≠ v₂ := h12.ne
  have hv₂₃_ne : v₂ ≠ v₃ := h23.ne
  have hv₀₂_ne : v₀ ≠ v₂ := ne_of_dist_eq_two hd02
  have hv₁₃_ne : v₁ ≠ v₃ := ne_of_dist_eq_two hd13
  have hv₀₃_ne : v₀ ≠ v₃ := ne_of_dist_eq_three hd03
  have hn02 : ¬ G.Adj v₀ v₂ := not_adj_of_dist_eq_two hd02
  have hn13 : ¬ G.Adj v₁ v₃ := not_adj_of_dist_eq_two hd13
  have hn03 : ¬ G.Adj v₀ v₃ := not_adj_of_dist_eq_three hd03
  have huv₁_ne : u ≠ v₁ := by
    intro heq
    subst heq
    exact hv₀₂_ne (huniq_u v₂ h12).symm
  have hn_u : ∀ x : α, x ≠ v₀ → ¬ G.Adj u x := fun x hx hadj => hx (huniq_u x hadj)
  have hn_u_of_adj : ∀ a b : α, G.Adj a b → b ≠ v₀ → a ≠ u := by
    intro a b hab hbv heq
    subst heq
    exact hbv (huniq_u b hab)
  have hd0u : G.dist v₀ u = 1 := dist_eq_one_iff_adj.mpr huv₀.symm
  have huv₂_ne' : u ≠ v₂ := by
    intro heq; rw [heq] at hd0u; omega
  have huv₃_ne : u ≠ v₃ := by
    intro heq; rw [heq] at hd0u; omega
  have hnu1 : ¬ G.Adj u v₁ := hn_u v₁ hv₀₁_ne.symm
  have hnu2 : ¬ G.Adj u v₂ := hn_u v₂ hv₀₂_ne.symm
  have hnu3 : ¬ G.Adj u v₃ := hn_u v₃ hv₀₃_ne.symm
  -- Facts about y (from G.dist v₁ y = 3)
  have hd1u : G.dist v₁ u ≤ 2 := by
    have := h.dist_triangle (u := v₁) (v := v₀) (w := u)
    have h10 : G.dist v₁ v₀ = 1 := dist_eq_one_iff_adj.mpr h01.symm
    have h0u : G.dist v₀ u = 1 := dist_eq_one_iff_adj.mpr huv₀.symm
    omega
  have hd10 : G.dist v₁ v₀ = 1 := dist_eq_one_iff_adj.mpr h01.symm
  have hd12 : G.dist v₁ v₂ = 1 := dist_eq_one_iff_adj.mpr h12
  have hyu_ne : y ≠ u := by intro heq; rw [heq] at hd1y; omega
  have hyv₀_ne : y ≠ v₀ := by intro heq; rw [heq] at hd1y; omega
  have hyv₁_ne : y ≠ v₁ := (ne_of_dist_eq_three hd1y).symm
  have hyv₂_ne : y ≠ v₂ := by intro heq; rw [heq] at hd1y; omega
  have hyv₃_ne : y ≠ v₃ := by intro heq; rw [heq] at hd1y; omega
  have hyz_ne : y ≠ z := (ne_of_dist_eq_two hdzy).symm
  have hyw_ne : y ≠ w := hwy.symm.ne
  have hnyu : ¬ G.Adj y u := fun hadj => hn_u y hyv₀_ne hadj.symm
  have hny0 : ¬ G.Adj y v₀ := by
    intro hadj
    have htri := h.dist_triangle (u := v₁) (v := v₀) (w := y)
    have h0y : G.dist v₀ y = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega
  have hny1 : ¬ G.Adj y v₁ := fun hadj => not_adj_of_dist_eq_three hd1y hadj.symm
  have hny2 : ¬ G.Adj y v₂ := by
    intro hadj
    have htri := h.dist_triangle (u := v₁) (v := v₂) (w := y)
    have h2y : G.dist v₂ y = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega
  have hnyz : ¬ G.Adj y z := fun hadj => not_adj_of_dist_eq_two hdzy hadj.symm
  -- Facts about w (from G.dist v₁ w = 2 and G.Adj w y)
  have hwu_ne : w ≠ u := hn_u_of_adj w y hwy hyv₀_ne
  have hwv₀_ne : w ≠ v₀ := by intro heq; rw [heq] at hd1w; omega
  have hwv₁_ne : w ≠ v₁ := (ne_of_dist_eq_two hd1w).symm
  have hwv₂_ne : w ≠ v₂ := by intro heq; rw [heq] at hd1w; omega
  have hwz_ne : w ≠ z := hzw.symm.ne
  have hnw1 : ¬ G.Adj w v₁ := fun hadj => not_adj_of_dist_eq_two hd1w hadj.symm
  have hnwu : ¬ G.Adj w u := fun hadj => hn_u w hwv₀_ne hadj.symm
  -- Helper to conclude 6 ≤ largestInducedTreeSize G from a 6-vertex induced tree
  have finish : ∀ {s : Finset α},
      (G.induce (s : Set α)).IsTree ∧ s.card = 6 → 6 ≤ largestInducedTreeSize G := by
    intro s ⟨hT, hcard⟩
    exact hcard ▸ card_le_largestInducedTreeSize hT
  -- Case split on G.Adj y v₃
  by_cases hy3 : G.Adj y v₃
  · -- Case 1: {u, v₀, v₁, v₂, v₃, y}
    have t1 := isTree_pair huv₀
    have t2 := isTree_insert_card t1 (by simp [hv₀₁_ne.symm, huv₁_ne.symm])
      (by simp) h01.symm (by
      rintro b hb h1b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact absurd h1b.symm hnu1
      · rfl)
    have t3 := isTree_insert_card t2 (by simp [hv₁₂_ne.symm, hv₀₂_ne.symm, huv₂_ne'.symm])
      (by simp) h12.symm (by
      rintro b hb h2b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rfl
      · exact absurd h2b.symm hnu2
      · exact absurd h2b.symm hn02)
    have t4 := isTree_insert_card t3 (by simp [hv₂₃_ne.symm, hv₁₃_ne.symm, hv₀₃_ne.symm, huv₃_ne.symm])
      (by simp) h23.symm (by
      rintro b hb h3b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd h3b.symm hn13
      · exact absurd h3b.symm hnu3
      · exact absurd h3b.symm hn03)
    have t5 := isTree_insert_card t4 (by simp [hyv₃_ne, hyv₂_ne, hyv₁_ne, hyv₀_ne, hyu_ne])
      (by simp) hy3 (by
      rintro b hb hyb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hyb hny2
      · exact absurd hyb hny1
      · exact absurd hyb hnyu
      · exact absurd hyb hny0)
    exact finish t5
  · -- Remaining cases: ¬ G.Adj y v₃, hence w ≠ v₃
    have hwv₃_ne : w ≠ v₃ := by
      intro heq
      rw [heq] at hwy
      exact hy3 hwy.symm
    by_cases hw2 : G.Adj w v₂
    · by_cases hw0 : G.Adj w v₀
      · by_cases hw3 : G.Adj w v₃
        · -- Case 2c: {u, v₀, v₁, w, v₃, y}
          have t1 := isTree_pair huv₀
          have t2 := isTree_insert_card t1 (by simp [hv₀₁_ne.symm, huv₁_ne.symm])
            (by simp) h01.symm (by
            rintro b hb h1b
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact absurd h1b.symm hnu1
            · rfl)
          have t3 := isTree_insert_card t2 (by simp [hwv₁_ne, hwu_ne, hwv₀_ne])
            (by simp) hw0 (by
            rintro b hb hwb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact absurd hwb hnw1
            · exact absurd hwb hnwu
            · rfl)
          have t4 := isTree_insert_card t3 (by simp [hwv₃_ne.symm, hv₁₃_ne.symm, huv₃_ne.symm, hv₀₃_ne.symm])
            (by simp) hw3.symm (by
            rintro b hb h3b
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd h3b.symm hn13
            · exact absurd h3b.symm hnu3
            · exact absurd h3b.symm hn03)
          have t5 := isTree_insert_card t4 (by simp [hyv₃_ne, hyw_ne, hyv₁_ne, hyu_ne, hyv₀_ne])
            (by simp) hwy.symm (by
            rintro b hb hyb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact absurd hyb hy3
            · rfl
            · exact absurd hyb hny1
            · exact absurd hyb hnyu
            · exact absurd hyb hny0)
          exact finish t5
        · -- Case 2b: {u, v₀, w, y, v₂, v₃}
          have t1 := isTree_pair huv₀
          have t2 := isTree_insert_card t1 (by simp [hwu_ne, hwv₀_ne])
            (by simp) hw0 (by
            rintro b hb hwb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact absurd hwb hnwu
            · rfl)
          have t3 := isTree_insert_card t2 (by simp [hyw_ne, hyu_ne, hyv₀_ne])
            (by simp) hwy.symm (by
            rintro b hb hyb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · rfl
            · exact absurd hyb hnyu
            · exact absurd hyb hny0)
          have t4 := isTree_insert_card t3 (by simp [hyv₂_ne.symm, hwv₂_ne.symm, huv₂_ne'.symm, hv₀₂_ne.symm])
            (by simp) hw2.symm (by
            rintro b hb h2b
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact absurd h2b.symm hny2
            · rfl
            · exact absurd h2b.symm hnu2
            · exact absurd h2b.symm hn02)
          have t5 := isTree_insert_card t4 (by simp [hv₂₃_ne.symm, hyv₃_ne.symm, hwv₃_ne.symm, huv₃_ne.symm, hv₀₃_ne.symm])
            (by simp) h23.symm (by
            rintro b hb h3b
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact absurd h3b.symm hy3
            · exact absurd h3b.symm hw3
            · exact absurd h3b.symm hnu3
            · exact absurd h3b.symm hn03)
          exact finish t5
      · -- Case 2a: {u, v₀, v₁, v₂, w, y}
        have t1 := isTree_pair huv₀
        have t2 := isTree_insert_card t1 (by simp [hv₀₁_ne.symm, huv₁_ne.symm])
          (by simp) h01.symm (by
          rintro b hb h1b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact absurd h1b.symm hnu1
          · rfl)
        have t3 := isTree_insert_card t2 (by simp [hv₁₂_ne.symm, huv₂_ne'.symm, hv₀₂_ne.symm])
          (by simp) h12.symm (by
          rintro b hb h2b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · rfl
          · exact absurd h2b.symm hnu2
          · exact absurd h2b.symm hn02)
        have t4 := isTree_insert_card t3 (by simp [hwv₂_ne, hwv₁_ne, hwu_ne, hwv₀_ne])
          (by simp) hw2 (by
          rintro b hb hwb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hwb hnw1
          · exact absurd hwb hnwu
          · exact absurd hwb hw0)
        have t5 := isTree_insert_card t4 (by simp [hyw_ne, hyv₂_ne, hyv₁_ne, hyu_ne, hyv₀_ne])
          (by simp) hwy.symm (by
          rintro b hb hyb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hyb hny2
          · exact absurd hyb hny1
          · exact absurd hyb hnyu
          · exact absurd hyb hny0)
        exact finish t5
    · by_cases hw0 : G.Adj w v₀
      · -- Case 2d: {u, v₀, v₁, v₂, w, y}
        have t1 := isTree_pair huv₀
        have t2 := isTree_insert_card t1 (by simp [hv₀₁_ne.symm, huv₁_ne.symm])
          (by simp) h01.symm (by
          rintro b hb h1b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact absurd h1b.symm hnu1
          · rfl)
        have t3 := isTree_insert_card t2 (by simp [hv₁₂_ne.symm, huv₂_ne'.symm, hv₀₂_ne.symm])
          (by simp) h12.symm (by
          rintro b hb h2b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · rfl
          · exact absurd h2b.symm hnu2
          · exact absurd h2b.symm hn02)
        have t4 := isTree_insert_card t3 (by simp [hwv₂_ne, hwv₁_ne, hwu_ne, hwv₀_ne])
          (by simp) hw0 (by
          rintro b hb hwb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · exact absurd hwb hw2
          · exact absurd hwb hnw1
          · exact absurd hwb hnwu
          · rfl)
        have t5 := isTree_insert_card t4 (by simp [hyw_ne, hyv₂_ne, hyv₁_ne, hyu_ne, hyv₀_ne])
          (by simp) hwy.symm (by
          rintro b hb hyb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hyb hny2
          · exact absurd hyb hny1
          · exact absurd hyb hnyu
          · exact absurd hyb hny0)
        exact finish t5
      · -- Remaining cases: ¬ G.Adj w v₂ and ¬ G.Adj w v₀
        -- Hence z ≠ v₂, z ≠ v₀, z ≠ u, z ≠ v₁, z ≠ v₃, z ≠ w, z ≠ y
        have hzv₀_ne : z ≠ v₀ := fun heq => hw0 (heq ▸ hzw.symm)
        have hzv₂_ne : z ≠ v₂ := fun heq => hw2 (heq ▸ hzw.symm)
        have hzu_ne : z ≠ u := hn_u_of_adj z w hzw hwv₀_ne
        have hzv₁_ne : z ≠ v₁ := h1z.symm.ne
        have hzv₃_ne : z ≠ v₃ := fun heq => hn13 (heq ▸ h1z)
        have hnzu : ¬ G.Adj z u := fun hadj => hn_u z hzv₀_ne hadj.symm
        by_cases hz0 : G.Adj z v₀
        · -- Since G.Adj z v₀ and dist v₀ v₃ = 3, ¬ G.Adj z v₃
          have hnz3 : ¬ G.Adj z v₃ := by
            intro hadj
            have htri := h.dist_triangle (u := v₀) (v := z) (w := v₃)
            have h0z : G.dist v₀ z = 1 := dist_eq_one_iff_adj.mpr hz0.symm
            have hz3 : G.dist z v₃ = 1 := dist_eq_one_iff_adj.mpr hadj
            omega
          by_cases hw3 : G.Adj w v₃
          · -- Case 2f: {u, v₀, z, w, v₃, y}
            have t1 := isTree_pair huv₀
            have t2 := isTree_insert_card t1 (by simp [hzu_ne, hzv₀_ne])
              (by simp) hz0 (by
              rintro b hb hzb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · exact absurd hzb hnzu
              · rfl)
            have t3 := isTree_insert_card t2 (by simp [hwz_ne, hwu_ne, hwv₀_ne])
              (by simp) hzw.symm (by
              rintro b hb hwb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl
              · rfl
              · exact absurd hwb hnwu
              · exact absurd hwb hw0)
            have t4 := isTree_insert_card t3 (by simp [hwv₃_ne.symm, hzv₃_ne.symm, huv₃_ne.symm, hv₀₃_ne.symm])
              (by simp) hw3.symm (by
              rintro b hb h3b
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd h3b.symm hnz3
              · exact absurd h3b.symm hnu3
              · exact absurd h3b.symm hn03)
            have t5 := isTree_insert_card t4 (by simp [hyv₃_ne, hyw_ne, hyz_ne, hyu_ne, hyv₀_ne])
              (by simp) hwy.symm (by
              rintro b hb hyb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl | rfl
              · exact absurd hyb hy3
              · rfl
              · exact absurd hyb hnyz
              · exact absurd hyb hnyu
              · exact absurd hyb hny0)
            exact finish t5
          · by_cases hz2 : G.Adj z v₂
            · -- Case 2h: {u, v₀, z, v₂, v₃, w}
              have t1 := isTree_pair huv₀
              have t2 := isTree_insert_card t1 (by simp [hzu_ne, hzv₀_ne])
                (by simp) hz0 (by
                rintro b hb hzb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl
                · exact absurd hzb hnzu
                · rfl)
              have t3 := isTree_insert_card t2 (by simp [hzv₂_ne.symm, huv₂_ne'.symm, hv₀₂_ne.symm])
                (by simp) hz2.symm (by
                rintro b hb h2b
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl
                · rfl
                · exact absurd h2b.symm hnu2
                · exact absurd h2b.symm hn02)
              have t4 := isTree_insert_card t3 (by simp [hv₂₃_ne.symm, hzv₃_ne.symm, huv₃_ne.symm, hv₀₃_ne.symm])
                (by simp) h23.symm (by
                rintro b hb h3b
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl | rfl
                · rfl
                · exact absurd h3b.symm hnz3
                · exact absurd h3b.symm hnu3
                · exact absurd h3b.symm hn03)
              have t5 := isTree_insert_card t4 (by simp [hwv₃_ne, hwv₂_ne, hwz_ne, hwu_ne, hwv₀_ne])
                (by simp) hzw.symm (by
                rintro b hb hwb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl | rfl | rfl
                · exact absurd hwb hw3
                · exact absurd hwb hw2
                · rfl
                · exact absurd hwb hnwu
                · exact absurd hwb hw0)
              exact finish t5
            · -- Case 2g: {v₃, v₂, v₁, z, w, y}
              have t1 := isTree_pair h12.symm
              have t2 := isTree_insert_card t1 (by simp [hv₂₃_ne.symm, hv₁₃_ne.symm])
                (by simp) h23.symm (by
                rintro b hb h3b
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl
                · rfl
                · exact absurd h3b.symm hn13)
              have t3 := isTree_insert_card t2 (by simp [hzv₃_ne, hzv₂_ne, hzv₁_ne])
                (by simp) h1z.symm (by
                rintro b hb hzb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl
                · exact absurd hzb hnz3
                · exact absurd hzb hz2
                · rfl)
              have t4 := isTree_insert_card t3 (by simp [hwz_ne, hwv₃_ne, hwv₂_ne, hwv₁_ne])
                (by simp) hzw.symm (by
                rintro b hb hwb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl | rfl
                · rfl
                · exact absurd hwb hw3
                · exact absurd hwb hw2
                · exact absurd hwb hnw1)
              have t5 := isTree_insert_card t4 (by simp [hyw_ne, hyz_ne, hyv₃_ne, hyv₂_ne, hyv₁_ne])
                (by simp) hwy.symm (by
                rintro b hb hyb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl | rfl | rfl
                · rfl
                · exact absurd hyb hnyz
                · exact absurd hyb hy3
                · exact absurd hyb hny2
                · exact absurd hyb hny1)
              exact finish t5
        · -- Case 2e: {u, v₀, v₁, z, w, y}
          have t1 := isTree_pair huv₀
          have t2 := isTree_insert_card t1 (by simp [hv₀₁_ne.symm, huv₁_ne.symm])
            (by simp) h01.symm (by
            rintro b hb h1b
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact absurd h1b.symm hnu1
            · rfl)
          have t3 := isTree_insert_card t2 (by simp [hzv₁_ne, hzu_ne, hzv₀_ne])
            (by simp) h1z.symm (by
            rintro b hb hzb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · rfl
            · exact absurd hzb hnzu
            · exact absurd hzb hz0)
          have t4 := isTree_insert_card t3 (by simp [hwz_ne, hwv₁_ne, hwu_ne, hwv₀_ne])
            (by simp) hzw.symm (by
            rintro b hb hwb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd hwb hnw1
            · exact absurd hwb hnwu
            · exact absurd hwb hw0)
          have t5 := isTree_insert_card t4 (by simp [hyw_ne, hyz_ne, hyv₁_ne, hyu_ne, hyv₀_ne])
            (by simp) hwy.symm (by
            rintro b hb hyb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact absurd hyb hnyz
            · exact absurd hyb hny1
            · exact absurd hyb hnyu
            · exact absurd hyb hny0)
          exact finish t5

end Helpers

-- CLAIM: partial
theorem conjecture84_partial {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree)
    (hcase : 2 ≤ G.minDegree ∨ G.radius.toNat ≤ 3 ∨ 2 * G.radius.toNat - 1 ≤ G.diam) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have hdiam_tree : G.diam + 1 ≤ largestInducedTreeSize G :=
    diam_add_one_le_largestInducedTreeSize G h
  have hrad_diam : G.radius.toNat ≤ G.diam := radius_toNat_le_diam G h
  by_cases hδ2 : 2 ≤ G.minDegree
  · have hrad_le_tree : G.radius.toNat ≤ largestInducedTreeSize G := by omega
    have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := Nat.cast_pos.mpr hδ
    have h2_le_δ : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ2
    have hrad_real : (G.radius.toNat : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
      exact_mod_cast hrad_le_tree
    rw [div_le_iff₀ hδ_pos]
    nlinarith
  · have hδ1 : G.minDegree = 1 := by omega
    have hgoal_nat : 2 * G.radius.toNat ≤ largestInducedTreeSize G →
        2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
      intro hle
      rw [hδ1, Nat.cast_one, div_one]
      exact_mod_cast hle
    apply hgoal_nat
    rcases hcase with h2 | hrad3 | hdiam2r
    · exact absurd h2 hδ2
    · have hr0 : G.radius ≠ 0 := radius_ne_zero_of_nontrivial
      have hrtop : G.radius ≠ ⊤ := radius_ne_top_iff.mpr h
      have hr_pos : 1 ≤ G.radius.toNat := by
        have hnz : G.radius.toNat ≠ 0 := by
          intro hz
          rcases ENat.toNat_eq_zero.mp hz with h0 | htop <;> contradiction
        omega
      obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
      obtain ⟨v₀, huv₀, huniq_u⟩ :=
        degree_eq_one_iff_existsUnique_adj.mp (hu.symm.trans hδ1)
      have hr_cases : G.radius.toNat = 1 ∨ G.radius.toNat = 2 ∨ G.radius.toNat = 3 := by
        omega
      rcases hr_cases with hr1 | hr2 | hr3
      · rw [hr1]
        have t1 := isTree_pair huv₀
        have hle := card_le_largestInducedTreeSize t1.1
        omega
      · rw [hr2]
        obtain ⟨v₁, v₂, h01, h12, hd02⟩ := exists_dist_two_prefix G h (by omega) v₀
        have hv₀₂_ne : v₀ ≠ v₂ := ne_of_dist_eq_two hd02
        have hn02 : ¬ G.Adj v₀ v₂ := not_adj_of_dist_eq_two hd02
        have huv₁_ne : u ≠ v₁ := fun heq => hv₀₂_ne (huniq_u v₂ (heq ▸ h12)).symm
        have hd0u : G.dist v₀ u = 1 := dist_eq_one_iff_adj.mpr huv₀.symm
        have huv₂_ne : u ≠ v₂ := by intro heq; rw [heq] at hd0u; omega
        have hnu1 : ¬ G.Adj u v₁ := fun hadj => h01.ne.symm (huniq_u v₁ hadj)
        have hnu2 : ¬ G.Adj u v₂ := fun hadj => hv₀₂_ne.symm (huniq_u v₂ hadj)
        have t1 := isTree_pair huv₀
        have t2 := isTree_insert_card t1 (by simp [h01.ne.symm, huv₁_ne.symm])
          (by simp) h01.symm (by
          rintro b hb h1b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact absurd h1b.symm hnu1
          · rfl)
        have t3 := isTree_insert_card t2 (by simp [h12.ne.symm, huv₂_ne.symm, hv₀₂_ne.symm])
          (by simp) h12.symm (by
          rintro b hb h2b
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · rfl
          · exact absurd h2b.symm hnu2
          · exact absurd h2b.symm hn02)
        have hle := card_le_largestInducedTreeSize t3.1
        omega
      · rw [hr3]
        exact rad_eq_three_six_le_tree G h (by omega) huv₀ huniq_u
    · have h1r : 1 ≤ G.radius.toNat := by
        have hr0 : G.radius ≠ 0 := radius_ne_zero_of_nontrivial
        have hrtop : G.radius ≠ ⊤ := radius_ne_top_iff.mpr h
        have hnz : G.radius.toNat ≠ 0 := by
          intro hz
          rcases ENat.toNat_eq_zero.mp hz with h0 | htop <;> contradiction
        omega
      omega

end WowiiConj84
