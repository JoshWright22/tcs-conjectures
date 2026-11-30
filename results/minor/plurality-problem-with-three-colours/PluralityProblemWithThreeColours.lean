import Mathlib

/-!
# The plurality problem with three colours: exact values for small `n`

Source: M. Aigner, G. De Marco, M. Montangero, *The plurality problem with three colors and more*,
Theoret. Comput. Sci. 337 (2005) 319-330, https://doi.org/10.1016/j.tcs.2004.12.035.

There are `n` balls, each coloured with one of three colours. Paul repeatedly picks two balls and
asks whether they have the same colour; Carole answers yes or no. Paul must end either by producing
a ball of the plurality colour (a colour whose balls strictly outnumber the balls of each other
colour) or by stating that there is no plurality colour. `L3 n` is the number of questions Paul
needs in the worst case with the best strategy. The paper proves
`3 * ⌊n/2⌋ - 2 ≤ L3 n ≤ ⌊5n/3⌋ - 2` and leaves the gap open.

## What is proved here (PARTIAL: small cases only)

`PluralityThree.L3_small`: for every `n` with `2 ≤ n ≤ 7`, `L3 n = ⌊5n/3⌋ - 2`, that is
`L3 2, ..., L3 7 = 1, 3, 4, 6, 8, 9`. So for these `n` the paper's upper bound is the exact value, and
its lower bound is not tight for `n = 3, 5, 6, 7`.
Nothing is proved for `n > 7`; the general question stays open.

## How

* Upper bounds: an explicit strategy tree for each `n`, checked against all `3 ^ n` colourings.
* Lower bounds: an explicit adversary certificate for each `n`: a list of knowledge states (sets of
  colourings given by answered comparisons), each with a bound `b` meaning "no strategy tree of
  depth `< b` is correct on this state". For every state and every pair of balls, the certificate
  names an answer and a target state whose (relabelled) colourings are all still possible after
  that answer, with bound at least `b - 1`. Soundness is `lower_aux`, by induction on tree depth.
* Sets of colourings are `Nat` bitmasks over the `3 ^ n` colourings; all checks are evaluated by the
  Lean kernel (`decide +kernel`).

Modelling notes: a strategy is a binary decision tree (`Tree`); a query may name the same ball twice,
which is useless for Paul and does not change `L3`.
-/

namespace PluralityThree

/-! ## The problem -/

/-- A colouring of `n` balls with three colours. -/
abbrev Colouring (n : ℕ) := Fin n → Fin 3

/-- A strategy of Paul: either stop with a verdict (`some a`: "ball `a` has the plurality colour",
`none`: "there is no plurality colour"), or ask whether balls `i` and `j` have the same colour and
continue with `yes` or `no` according to Carole's answer. -/
inductive Tree (n : ℕ) where
  | leaf (ans : Option (Fin n)) : Tree n
  | ask (i j : Fin n) (yes no : Tree n) : Tree n

variable {n : ℕ}

/-- Worst-case number of questions asked by a strategy. -/
def Tree.depth : Tree n → ℕ
  | .leaf _ => 0
  | .ask _ _ y no => max y.depth no.depth + 1

/-- The verdict the strategy reaches when Carole answers truthfully about the colouring `c`. -/
def Tree.run (c : Colouring n) : Tree n → Option (Fin n)
  | .leaf a => a
  | .ask i j y no => if c i = c j then y.run c else no.run c

/-- Number of balls of colour `k`. -/
def count (c : Colouring n) (k : Fin 3) : ℕ := (Finset.univ.filter fun i => c i = k).card

/-- Ball `a` is a plurality ball: its colour strictly outnumbers each other colour. -/
def IsPlur (c : Colouring n) (a : Fin n) : Prop :=
  ∀ k : Fin 3, k ≠ c a → count c k < count c (c a)

instance (c : Colouring n) (a : Fin n) : Decidable (IsPlur c a) := by
  unfold IsPlur; infer_instance

/-- Paul's final statement `o` is true for the colouring `c`. -/
def Verdict (c : Colouring n) : Option (Fin n) → Prop
  | some a => IsPlur c a
  | none => ∀ a, ¬ IsPlur c a

instance (c : Colouring n) : (o : Option (Fin n)) → Decidable (Verdict c o)
  | some a => inferInstanceAs (Decidable (IsPlur c a))
  | none => inferInstanceAs (Decidable (∀ a, ¬ IsPlur c a))

/-- A strategy is correct if its verdict is true for every colouring. -/
def Tree.Correct (t : Tree n) : Prop := ∀ c : Colouring n, Verdict c (t.run c)

/-- `L3 n`: the least worst-case number of questions of a correct strategy for `n` balls. -/
noncomputable def L3 (n : ℕ) : ℕ := sInf {d | ∃ t : Tree n, t.Correct ∧ t.depth = d}

/-! ### Sanity tests of the definitions -/

example : IsPlur (![0, 0, 1] : Colouring 3) 0 := by decide
example : ¬ IsPlur (![0, 0, 1] : Colouring 3) 2 := by decide
example : IsPlur (![2, 0, 1, 2, 0, 2] : Colouring 6) 3 := by decide
-- a tie between the two largest colour classes: no plurality
example : ∀ a, ¬ IsPlur (![0, 0, 1, 1] : Colouring 4) a := by decide
example : ∀ a, ¬ IsPlur (![0, 1, 2] : Colouring 3) a := by decide
example : count (![2, 0, 1, 2, 0, 2] : Colouring 6) 2 = 3 := by decide
-- the one-question strategy for two balls
example : (Tree.ask 0 1 (.leaf (some 0)) (.leaf none) : Tree 2).run ![1, 1] = some 0 := by decide
example : (Tree.ask 0 1 (.leaf (some 0)) (.leaf none) : Tree 2).run ![1, 2] = none := by decide
example : (Tree.ask 0 1 (.leaf (some 0)) (.leaf none) : Tree 2).depth = 1 := by decide
example : Verdict (![1, 1] : Colouring 2) (some 0) := by decide
example : Verdict (![1, 2] : Colouring 2) none := by decide

/-! ## Relabelling the balls -/

/-- Rename the balls in a strategy. -/
def Tree.map (σ : Fin n → Fin n) : Tree n → Tree n
  | .leaf a => .leaf (a.map σ)
  | .ask i j y no => .ask (σ i) (σ j) (y.map σ) (no.map σ)

theorem Tree.depth_map (σ : Fin n → Fin n) (t : Tree n) : (t.map σ).depth = t.depth := by
  induction t with
  | leaf a => rfl
  | ask i j y no ihy ihn => simp only [Tree.map, Tree.depth, ihy, ihn]

theorem Tree.run_map (σ : Fin n → Fin n) (t : Tree n) (c : Colouring n) :
    (t.map σ).run c = (t.run (c ∘ σ)).map σ := by
  induction t with
  | leaf a => rfl
  | ask i j y no ihy ihn =>
    simp only [Tree.map, Tree.run, Function.comp_apply]
    split_ifs
    · exact ihy
    · exact ihn

theorem count_comp (σ : Equiv.Perm (Fin n)) (c : Colouring n) (k : Fin 3) :
    count (c ∘ σ) k = count c k := by
  unfold count
  exact Finset.card_equiv σ (by simp)

theorem isPlur_comp (σ : Equiv.Perm (Fin n)) (c : Colouring n) (a : Fin n) :
    IsPlur (c ∘ σ) a ↔ IsPlur c (σ a) := by
  simp only [IsPlur, count_comp, Function.comp_apply]

theorem verdict_map (σ : Equiv.Perm (Fin n)) (t : Tree n) (d : Colouring n) :
    Verdict d ((t.map σ).run d) ↔ Verdict (d ∘ σ) (t.run (d ∘ σ)) := by
  rw [Tree.run_map]
  cases t.run (d ∘ σ) with
  | none =>
    simp only [Option.map_none, Verdict]
    constructor
    · intro H a; rw [isPlur_comp]; exact H _
    · intro H a
      have := H (σ.symm a)
      rwa [isPlur_comp, Equiv.apply_symm_apply] at this
  | some a =>
    simp only [Option.map_some, Verdict]
    exact (isPlur_comp σ d a).symm

/-! ## Colourings as base-3 numbers, sets of colourings as bitmasks -/

/-- The `i`-th base-3 digit of `x`. -/
def dig (x i : ℕ) : ℕ := x / 3 ^ i % 3

/-- The colouring coded by the number `x`. -/
def dec (n : ℕ) (x : ℕ) : Colouring n := fun i => ⟨dig x i, Nat.mod_lt _ (by norm_num)⟩

theorem exists_code : ∀ (n : ℕ) (c : Colouring n), ∃ x, x < 3 ^ n ∧ dec n x = c
  | 0, c => ⟨0, by norm_num, funext fun i => i.elim0⟩
  | n + 1, c => by
    obtain ⟨x, hx, hc⟩ := exists_code n (fun i => c i.succ)
    have h0 := (c 0).isLt
    refine ⟨(c 0).val + 3 * x, by rw [pow_succ]; omega, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      show ((c 0).val + 3 * x) / 3 ^ 0 % 3 = (c 0).val
      rw [pow_zero, Nat.div_one]; omega
    · apply Fin.ext
      have h2 : x / 3 ^ j.val % 3 = (c j.succ).val := congrArg Fin.val (congrFun hc j)
      show ((c 0).val + 3 * x) / 3 ^ (j.val + 1) % 3 = (c j.succ).val
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have h3 : ((c 0).val + 3 * x) / 3 = x := by omega
      rw [h3, h2]

/-- `mk P k b`: the bitmask whose bit `y < 3 ^ k` is `P (b + y)`. -/
def mk (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, b => if P b then 1 else 0
  | k + 1, b =>
    mk P k b ||| (mk P k (b + 3 ^ k) <<< 3 ^ k) ||| (mk P k (b + 2 * 3 ^ k) <<< (2 * 3 ^ k))

theorem testBit_mk (P : ℕ → Bool) :
    ∀ k b y, (mk P k b).testBit y = (decide (y < 3 ^ k) && P (b + y))
  | 0, b, y => by
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · cases h : P b <;> simp [mk, h]
    · have hy' : y ≠ 0 := by omega
      have h1 : Nat.testBit 1 y = false := by
        rw [← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]; exact hy'
      cases h : P b <;> simp [mk, h, hy', h1]
  | k + 1, b, y => by
    have hp : 0 < 3 ^ k := by positivity
    simp only [mk, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_mk P k, pow_succ]
    generalize 3 ^ k = p at hp ⊢
    by_cases h1 : y < p
    · have a1 : ¬ p ≤ y := by omega
      have a2 : ¬ 2 * p ≤ y := by omega
      have a3 : y < p * 3 := by omega
      simp [h1, a1, a2, a3]
    · by_cases h2 : y < 2 * p
      · have a1 : p ≤ y := by omega
        have a2 : ¬ 2 * p ≤ y := by omega
        have a3 : y < p * 3 := by omega
        have a4 : y - p < p := by omega
        have a5 : b + p + (y - p) = b + y := by omega
        simp [h1, a1, a2, a3, a4, a5]
      · by_cases h3 : y < p * 3
        · have a1 : p ≤ y := by omega
          have a2 : 2 * p ≤ y := by omega
          have a4 : ¬ y - p < p := by omega
          have a5 : y - 2 * p < p := by omega
          have a6 : b + 2 * p + (y - 2 * p) = b + y := by omega
          simp [h1, a1, a2, h3, a4, a5, a6]
        · have a1 : p ≤ y := by omega
          have a2 : 2 * p ≤ y := by omega
          have a4 : ¬ y - p < p := by omega
          have a5 : ¬ y - 2 * p < p := by omega
          simp [h1, a1, a2, h3, a4, a5]

/-- The bitmask of all codes `x < 3 ^ n` with `P x`. -/
def maskOf (n : ℕ) (P : ℕ → Bool) : ℕ := mk P n 0

theorem testBit_maskOf (n : ℕ) (P : ℕ → Bool) (x : ℕ) :
    (maskOf n P).testBit x = (decide (x < 3 ^ n) && P x) := by
  rw [maskOf, testBit_mk, Nat.zero_add]

/-- The bitmask `m` represents the set `S` of colourings. -/
def Rep (n : ℕ) (m : ℕ) (S : Colouring n → Prop) : Prop :=
  ∀ x, m.testBit x = true ↔ x < 3 ^ n ∧ S (dec n x)

theorem rep_maskOf (P : ℕ → Bool) (S : Colouring n → Prop) (h : ∀ x, P x = true ↔ S (dec n x)) :
    Rep n (maskOf n P) S := by
  intro x; rw [testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq, h]

theorem Rep.congr {m : ℕ} {S S' : Colouring n → Prop} (h : Rep n m S) (hS : ∀ c, S c ↔ S' c) :
    Rep n m S' := fun x => by rw [h x, hS]

theorem Rep.and {m m' : ℕ} {S S' : Colouring n → Prop} (h : Rep n m S) (h' : Rep n m' S') :
    Rep n (m &&& m') (fun c => S c ∧ S' c) := by
  intro x; rw [Nat.testBit_and, Bool.and_eq_true, h x, h' x]; tauto

theorem Rep.xor {f m : ℕ} {S : Colouring n → Prop} (hf : Rep n f (fun _ => True)) (h : Rep n m S) :
    Rep n (f ^^^ m) (fun c => ¬ S c) := by
  intro x
  rw [Nat.testBit_xor]
  by_cases hx : x < 3 ^ n
  · have hf' : f.testBit x = true := (hf x).2 ⟨hx, trivial⟩
    by_cases hS : S (dec n x)
    · have hm : m.testBit x = true := (h x).2 ⟨hx, hS⟩
      simp [hf', hm, hS]
    · have hm : m.testBit x = false := by
        rw [← Bool.not_eq_true]; exact fun hm => hS ((h x).1 hm).2
      simp [hf', hm, hS, hx]
  · have hf' : f.testBit x = false := by
      rw [← Bool.not_eq_true]; exact fun hm => hx ((hf x).1 hm).1
    have hm : m.testBit x = false := by
      rw [← Bool.not_eq_true]; exact fun hm => hx ((h x).1 hm).1
    simp [hf', hm, hx]

theorem Rep.subset {m m' : ℕ} {S S' : Colouring n → Prop} (h : Rep n m S) (h' : Rep n m' S')
    (he : m' &&& m = m') : ∀ c, S' c → S c := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := exists_code n c
  have hb : m'.testBit x = true := (h' x).2 ⟨hx, hc⟩
  rw [← he, Nat.testBit_and, Bool.and_eq_true] at hb
  exact ((h x).1 hb.2).2

theorem Rep.exists_of_ne_zero {m : ℕ} {S : Colouring n → Prop} (h : Rep n m S) (hm : m ≠ 0) :
    ∃ c, S c := by
  by_contra hne
  apply hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, ← Bool.not_eq_true]
  intro hi
  exact hne ⟨_, ((h i).1 hi).2⟩

theorem Rep.not_of_eq_zero {m : ℕ} {S : Colouring n → Prop} (h : Rep n m S) (hm : m = 0)
    (c : Colouring n) : ¬ S c := by
  intro hc
  obtain ⟨x, hx, rfl⟩ := exists_code n c
  have hb := (h x).2 ⟨hx, hc⟩
  rw [hm, Nat.zero_testBit] at hb
  exact Bool.false_ne_true hb

/-! ## Plurality on codes, and the table of basic masks -/

/-- Number of balls `i < m` of colour `k` in the colouring coded by `x`. -/
def cnt (x k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cnt x k m + if dig x m = k then 1 else 0

theorem count_dec (n x : ℕ) (k : Fin 3) : count (dec n x) k = cnt x k.val n := by
  unfold count
  rw [Finset.card_filter]
  have key : ∀ m, ∑ i ∈ Finset.range m, (if dig x i = k.val then 1 else 0) = cnt x k.val m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, ih]; rfl
  rw [← key n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dec, Fin.ext_iff]

/-- Plurality of ball `a` stated on codes. -/
def plurN (n x a : ℕ) : Prop := ∀ k, k < 3 → k ≠ dig x a → cnt x k n < cnt x (dig x a) n

instance (n x a : ℕ) : Decidable (plurN n x a) := by unfold plurN; infer_instance

theorem isPlur_dec (n x : ℕ) (a : Fin n) : IsPlur (dec n x) a ↔ plurN n x a.val := by
  unfold IsPlur plurN
  simp only [count_dec]
  constructor
  · intro H k hk hne
    exact H ⟨k, hk⟩ (fun h => hne (congrArg Fin.val h))
  · intro H k hne
    exact H k.val k.isLt (fun h => hne (Fin.ext h))

/-- The basic masks: `q[i][j]` = "balls `i`, `j` have the same colour", `np[a]` = "ball `a` is not a
plurality ball", `full` = all colourings. -/
structure Tab where
  q : List (List ℕ)
  np : List ℕ
  full : ℕ

/-- Mask of "ball `a` is not a plurality ball". -/
def npMask (n a : ℕ) : ℕ := maskOf n fun x => decide (¬ plurN n x a)

def mkTab (n : ℕ) : Tab where
  q := (List.range n).map fun i => (List.range n).map fun j =>
    maskOf n fun x => decide (dig x i = dig x j)
  np := (List.range n).map fun a => npMask n a
  full := maskOf n fun _ => true

theorem getD_map_range {α : Type} (f : ℕ → α) (n i : ℕ) (d : α) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem rep_full : Rep n (mkTab n).full (fun _ => True) :=
  rep_maskOf _ _ (fun x => by simp)

theorem rep_q (i j : Fin n) :
    Rep n (((mkTab n).q.getD i.val []).getD j.val 0) (fun c => c i = c j) := by
  show Rep n ((((List.range n).map _).getD i.val []).getD j.val 0) _
  rw [getD_map_range _ _ _ _ i.isLt, getD_map_range _ _ _ _ j.isLt]
  exact rep_maskOf _ _ (fun x => by simp [dec, Fin.ext_iff])

theorem rep_np (a : Fin n) : Rep n ((mkTab n).np.getD a.val 0) (fun c => ¬ IsPlur c a) := by
  show Rep n (((List.range n).map _).getD a.val 0) _
  rw [getD_map_range _ _ _ _ a.isLt]
  exact rep_maskOf _ _ (fun x => by simp [isPlur_dec])

/-- Mask of "a plurality colour exists": the complement of "no ball is a plurality ball". -/
def anyMask (T : Tab) (n : ℕ) : ℕ :=
  T.full ^^^ (List.finRange n).foldr (fun a m => T.np.getD a.val 0 &&& m) T.full

theorem rep_np_all (L : List (Fin n)) :
    Rep n (L.foldr (fun a m => (mkTab n).np.getD a.val 0 &&& m) (mkTab n).full)
      (fun c => ∀ a ∈ L, ¬ IsPlur c a) := by
  induction L with
  | nil => exact rep_full.congr (fun c => by simp)
  | cons a L ih => exact ((rep_np a).and ih).congr (fun c => by simp)

theorem rep_any : Rep n (anyMask (mkTab n) n) (fun c => ∃ a, IsPlur c a) :=
  (rep_full.xor (rep_np_all (List.finRange n))).congr (fun c => by simp)

/-- The table is right as soon as its three fields are. -/
theorem tab_eq_of (n : ℕ) (T : Tab) (hq : (mkTab n).q = T.q) (hnp : (mkTab n).np = T.np)
    (hf : (mkTab n).full = T.full) : mkTab n = T := by
  cases T
  dsimp only at hq hnp hf
  subst hq hnp hf
  rfl

theorem np_eq_of (n : ℕ) (L : List ℕ) (hlen : L.length = n)
    (h : ∀ a, a < n → npMask n a = L.getD a 0) : (mkTab n).np = L := by
  show (List.range n).map (fun a => npMask n a) = L
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    have := h i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
    simp [this]

/-- Mask of the colourings in which "balls `i`, `j` have the same colour" has truth value `ans`. -/
def qm (T : Tab) (i j : ℕ) (ans : Bool) : ℕ :=
  if ans then (T.q.getD i []).getD j 0 else T.full ^^^ (T.q.getD i []).getD j 0

theorem rep_qm (i j : Fin n) (ans : Bool) :
    Rep n (qm (mkTab n) i.val j.val ans) (fun c => (c i = c j ↔ ans = true)) := by
  cases ans
  · exact (rep_full.xor (rep_q i j)).congr (fun c => by simp)
  · exact (rep_q i j).congr (fun c => by simp)

/-! ## Upper bound: checking a strategy tree -/

/-- Check that the strategy `t` is correct on the set of colourings with mask `m`. -/
def checkT (T : Tab) : Tree n → ℕ → Bool
  | .leaf none, m => m &&& anyMask T n == 0
  | .leaf (some a), m => m &&& T.np.getD a.val 0 == 0
  | .ask i j y no, m =>
    checkT T y (m &&& qm T i.val j.val true) && checkT T no (m &&& qm T i.val j.val false)

theorem checkT_sound : ∀ (t : Tree n) (m : ℕ) (S : Colouring n → Prop), Rep n m S →
    checkT (mkTab n) t m = true → ∀ c, S c → Verdict c (t.run c)
  | .leaf none, m, S, hm, h, c, hc => by
    simp only [checkT, beq_iff_eq] at h
    intro a ha
    exact (hm.and rep_any).not_of_eq_zero h c ⟨hc, a, ha⟩
  | .leaf (some a), m, S, hm, h, c, hc => by
    simp only [checkT, beq_iff_eq] at h
    by_contra ha
    exact (hm.and (rep_np a)).not_of_eq_zero h c ⟨hc, ha⟩
  | .ask i j y no, m, S, hm, h, c, hc => by
    simp only [checkT, Bool.and_eq_true] at h
    by_cases e : c i = c j
    · simp only [Tree.run, if_pos e]
      exact checkT_sound y _ _ (hm.and (rep_qm i j true)) h.1 c ⟨hc, by simpa using e⟩
    · simp only [Tree.run, if_neg e]
      exact checkT_sound no _ _ (hm.and (rep_qm i j false)) h.2 c ⟨hc, by simpa using e⟩

/-! ## Lower bound: checking an adversary certificate -/

/-- An answered comparison: balls `i`, `j` and whether they have the same colour. -/
abbrev Con (n : ℕ) := Fin n × Fin n × Bool

/-- The colouring `c` agrees with all answered comparisons in `L`. -/
def Sat (L : List (Con n)) (c : Colouring n) : Prop :=
  ∀ p ∈ L, (c p.1 = c p.2.1 ↔ p.2.2 = true)

def mapCon (σ : Fin n → Fin n) (p : Con n) : Con n := (σ p.1, σ p.2.1, p.2.2)

theorem sat_map (σ : Fin n → Fin n) (L : List (Con n)) (c : Colouring n) :
    Sat (L.map (mapCon σ)) c ↔ Sat L (c ∘ σ) := by
  unfold Sat
  constructor
  · intro H p hp
    exact H (mapCon σ p) (List.mem_map_of_mem hp)
  · intro H p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact H p' hp'

def consMask (T : Tab) (L : List (Con n)) : ℕ :=
  L.foldr (fun p m => qm T p.1.val p.2.1.val p.2.2 &&& m) T.full

theorem rep_consMask (L : List (Con n)) : Rep n (consMask (mkTab n) L) (Sat L) := by
  induction L with
  | nil => exact rep_full.congr (fun c => by simp [Sat])
  | cons p L ih => exact ((rep_qm p.1 p.2.1 p.2.2).and ih).congr (fun c => by simp [Sat])

/-- No verdict is right on the whole state: some colouring has a plurality colour, and every ball
fails to be a plurality ball in some colouring. -/
def nonterminal (T : Tab) (n m : ℕ) : Bool :=
  (m &&& anyMask T n != 0) && (List.finRange n).all fun a => m &&& T.np.getD a.val 0 != 0

theorem not_leaf {m : ℕ} {S : Colouring n → Prop} (hm : Rep n m S)
    (h : nonterminal (mkTab n) n m = true) (o : Option (Fin n)) :
    ¬ ∀ c, S c → Verdict c o := by
  simp only [nonterminal, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨h1, h2⟩ := h
  intro H
  cases o with
  | none =>
    obtain ⟨c, hc, a, ha⟩ := (hm.and rep_any).exists_of_ne_zero h1
    exact H c hc a ha
  | some a =>
    obtain ⟨c, hc, ha⟩ := (hm.and (rep_np a)).exists_of_ne_zero (h2 a)
    exact ha (H c hc)

/-- `σ` hits every ball. -/
def permOK (σ : Fin n → Fin n) : Bool :=
  (List.finRange n).foldr (fun a m => 2 ^ (σ a).val ||| m) 0 == 2 ^ n - 1

theorem testBit_foldr_pow (σ : Fin n → Fin n) (L : List (Fin n)) (b : ℕ) :
    (L.foldr (fun a m => 2 ^ (σ a).val ||| m) 0).testBit b = true ↔ ∃ a ∈ L, (σ a).val = b := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.testBit_or, Nat.testBit_two_pow, ih]

theorem surj_of_permOK (σ : Fin n → Fin n) (h : permOK σ = true) : Function.Surjective σ := by
  intro b
  have hb : (2 ^ n - 1).testBit b.val = true := by simp [Nat.testBit_two_pow_sub_one]
  rw [← beq_iff_eq.mp h, testBit_foldr_pow] at hb
  obtain ⟨a, -, ha⟩ := hb
  exact ⟨a, Fin.ext ha⟩

/-- One certificate state, as raw numbers: `bound`, the answered comparisons
(`i + 16 * j + 256 * ans` each) and the packed hints (52 bits for each pair `i < j`:
bit 0 = Carole's answer, bits 1-16 = index of the target state, then 4 bits per ball for the
relabelling). -/
structure Raw where
  bound : ℕ
  cons : List ℕ
  hints : ℕ

/-- The certificate: a binary tree of states, addressed by the bits of the index. -/
inductive BT where
  | leaf (r : Raw) : BT
  | node (l r : BT) : BT

def BT.get : BT → ℕ → Raw
  | .leaf r, _ => r
  | .node l r, k => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

def BT.all (p : Raw → Bool) : BT → Bool
  | .leaf r => p r
  | .node l r => l.all p && r.all p

theorem BT.all_node {p : Raw → Bool} {l r : BT} (hl : l.all p = true) (hr : r.all p = true) :
    (BT.node l r).all p = true := by
  simp only [BT.all, hl, hr, Bool.and_self]

theorem BT.all_get (p : Raw → Bool) : ∀ (t : BT) (k : ℕ), t.all p = true → p (t.get k) = true
  | .leaf r, _, h => h
  | .node l r, k, h => by
    simp only [BT.all, Bool.and_eq_true] at h
    simp only [BT.get]
    split_ifs
    · exact BT.all_get p l _ h.1
    · exact BT.all_get p r _ h.2

def toFin (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def pidx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

variable [NeZero n]

def rcons (n : ℕ) [NeZero n] (r : Raw) : List (Con n) :=
  r.cons.map fun k => (toFin n (k % 16), toFin n (k / 16 % 16), k / 256 == 1)

/-- The hint of state `r` for the question `i : j`: (answer, target index, relabelling). -/
def rhint (n : ℕ) [NeZero n] (r : Raw) (i j : ℕ) : Bool × ℕ × (Fin n → Fin n) :=
  let h := r.hints >>> (52 * pidx i j) % 2 ^ 52
  (h % 2 == 1, h / 2 % 2 ^ 16, fun a => toFin n (h >>> (17 + 4 * a.val) % 16))

/-- The hint for the question `i : j` at state `r` (mask `m`) is valid: the target state has bound
at least `r.bound - 1`, the relabelling is onto, and every relabelled colouring of the target state
lies in the state `r` restricted by Carole's answer. -/
def hintOK (T : Tab) (root : BT) (r : Raw) (m : ℕ) (i j : Fin n) : Bool :=
  let h := rhint n r i.val j.val
  let r' := root.get h.2.1
  let tm := consMask T ((rcons n r').map (mapCon h.2.2))
  decide (r.bound ≤ r'.bound + 1) && permOK h.2.2 && (tm &&& (m &&& qm T i.val j.val h.1) == tm)

def entryOK (T : Tab) (root : BT) (r : Raw) : Bool :=
  r.bound == 0 ||
    (nonterminal T n (consMask T (rcons n r)) &&
      (r.bound == 1 || (List.finRange n).all fun i => (List.finRange n).all fun j =>
        decide (j ≤ i) || hintOK T root r (consMask T (rcons n r)) i j))

theorem hint_step (root : BT) (d : ℕ)
    (ih : ∀ (t : Tree n) (r : Raw), t.depth < d → entryOK (n := n) (mkTab n) root r = true →
      (∀ c, Sat (rcons n r) c → Verdict c (t.run c)) → r.bound ≤ t.depth)
    (hroot : root.all (entryOK (n := n) (mkTab n) root) = true)
    (r : Raw) (i j : Fin n)
    (hij : hintOK (mkTab n) root r (consMask (mkTab n) (rcons n r)) i j = true)
    (y no : Tree n) (hy : y.depth < d) (hn : no.depth < d)
    (hc : ∀ c, Sat (rcons n r) c → Verdict c (if c i = c j then y.run c else no.run c)) :
    r.bound ≤ max y.depth no.depth + 1 := by
  simp only [hintOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hij
  obtain ⟨⟨hb, hperm⟩, hsub⟩ := hij
  generalize rhint n r i.val j.val = h at hb hperm hsub
  generalize hr' : root.get h.2.1 = r' at hb hsub
  have hsurj := surj_of_permOK _ hperm
  have hbij : Function.Bijective h.2.2 := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective h.2.2 hbij
  let s : Tree n := if h.1 = true then y else no
  have hs : ∀ c, Sat ((rcons n r').map (mapCon h.2.2)) c → Verdict c (s.run c) := by
    intro c hc'
    obtain ⟨h1, h2⟩ :=
      Rep.subset ((rep_consMask (rcons n r)).and (rep_qm i j h.1)) (rep_consMask _) hsub c hc'
    have h3 := hc c h1
    by_cases hans : h.1 = true
    · simp only [s, hans, if_true]; rwa [if_pos (h2.2 hans)] at h3
    · simp only [s, hans]; rwa [if_neg (fun he => hans (h2.1 he))] at h3
  have hs' : ∀ c, Sat (rcons n r') c → Verdict c ((s.map e.symm).run c) := by
    intro c hc'
    rw [verdict_map]
    apply hs
    rw [sat_map]
    have hcomp : (c ∘ e.symm) ∘ h.2.2 = c := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      exact Equiv.ofBijective_symm_apply_apply _ _ x
    rw [hcomp]; exact hc'
  have hsd : s.depth ≤ max y.depth no.depth := by
    by_cases hans : h.1 = true <;> simp [s, hans]
  have hfin := ih (s.map e.symm) r' (by rw [Tree.depth_map]; omega)
    (hr' ▸ BT.all_get _ root _ hroot) hs'
  rw [Tree.depth_map] at hfin
  omega

/-- Soundness of the certificate: a state with bound `b` admits no correct tree of depth `< b`. -/
theorem lower_aux (root : BT) (hroot : root.all (entryOK (n := n) (mkTab n) root) = true) :
    ∀ (d : ℕ) (t : Tree n) (r : Raw), t.depth < d → entryOK (n := n) (mkTab n) root r = true →
      (∀ c, Sat (rcons n r) c → Verdict c (t.run c)) → r.bound ≤ t.depth := by
  intro d
  induction d with
  | zero => intro t r hd; omega
  | succ d ih =>
    intro t r hd hr0 hc
    by_cases hb0 : r.bound = 0
    · omega
    have hr := hr0
    simp only [entryOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hb0, false_or] at hr
    obtain ⟨hnt, hh⟩ := hr
    cases t with
    | leaf o => exact absurd hc (not_leaf (rep_consMask _) hnt o)
    | ask i j y no =>
      simp only [Tree.depth] at hd ⊢
      rcases hh with hb1 | hh
      · omega
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        decide_eq_true_eq] at hh
      have hy : y.depth < d := by omega
      have hn : no.depth < d := by omega
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hint_step root d ih hroot r i j ((hh i j).resolve_left (not_le.mpr hij)) y no hy hn
          (fun c hc' => by simpa only [Tree.run] using hc c hc')
      · subst hij
        have := ih y r hy hr0 (fun c hc' => by simpa only [Tree.run, if_true] using hc c hc')
        omega
      · have := hint_step root d ih hroot r j i ((hh j i).resolve_left (not_le.mpr hij)) y no hy hn
          (fun c hc' => by
            have h3 := hc c hc'
            simp only [Tree.run] at h3
            by_cases e : c i = c j
            · rw [if_pos e] at h3; rw [if_pos e.symm]; exact h3
            · rw [if_neg e] at h3; rw [if_neg (fun e' => e e'.symm)]; exact h3)
        omega

/-! ## Putting both bounds together -/

/-- A strategy tree as raw numbers (`leaf 0` = "no plurality", `leaf (a + 1)` = ball `a`). -/
inductive RT where
  | leaf (a : ℕ) : RT
  | ask (i j : ℕ) (y no : RT) : RT

def RT.toTree (n : ℕ) [NeZero n] : RT → Tree n
  | .leaf 0 => .leaf none
  | .leaf (a + 1) => .leaf (some (toFin n a))
  | .ask i j y no => .ask (toFin n i) (toFin n j) (y.toTree n) (no.toTree n)

theorem L3_eq (n : ℕ) [NeZero n] (T : Tab) (hT : mkTab n = T) (rt : RT) (root : BT) (V : ℕ)
    (hu : checkT T (rt.toTree n) T.full = true) (hd : (rt.toTree n).depth = V)
    (hroot : root.all (entryOK (n := n) T root) = true) (hV : V ≤ (root.get 0).bound) :
    L3 n = V := by
  subst hT
  refine IsLeast.csInf_eq ⟨⟨rt.toTree n, ?_, hd⟩, ?_⟩
  · intro c
    exact checkT_sound _ _ _ rep_full hu c trivial
  · rintro d ⟨t, ht, rfl⟩
    have := lower_aux root hroot (t.depth + 1) t (root.get 0) (Nat.lt_succ_self _)
      (BT.all_get _ root _ hroot) (fun c _ => ht c)
    omega

/-! ## The certificates (machine generated) -/

/-! ### `n = 2` -/

noncomputable def tab2 : Tab where
  q := [[0x1ff, 0x111], [0x111, 0x1ff]]
  np := [0xee, 0xee]
  full := 0x1ff

noncomputable def tree2 : RT :=
  .ask 0 1 (.leaf 1) (.leaf 0)

noncomputable def cert2_0 : BT :=
  .leaf ⟨1, [], 0x200001⟩


noncomputable def cert2 : BT :=
  cert2_0

theorem cert2_0_ok : cert2_0.all (entryOK (n := 2) tab2 cert2) = true := by
  decide +kernel


theorem cert2_ok : cert2.all (entryOK (n := 2) tab2 cert2) = true :=
  cert2_0_ok

theorem np2_0 : npMask 2 0 = tab2.np.getD 0 0 := by decide +kernel

theorem np2_1 : npMask 2 1 = tab2.np.getD 1 0 := by decide +kernel

theorem q2_eq : (mkTab 2).q = tab2.q := by decide +kernel

theorem full2_eq : (mkTab 2).full = tab2.full := by decide +kernel

theorem tab2_eq : mkTab 2 = tab2 :=
  tab_eq_of 2 tab2 q2_eq
    (np_eq_of 2 _ rfl (fun a ha => by
      interval_cases a
      · exact np2_0
      · exact np2_1))
    full2_eq

theorem tree2_ok : checkT tab2 (tree2.toTree 2) tab2.full = true := by decide +kernel

theorem tree2_depth : (tree2.toTree 2).depth = 1 := by decide +kernel

theorem cert2_bound : 1 ≤ (cert2.get 0).bound := by decide +kernel

theorem L3_two : L3 2 = 1 :=
  L3_eq 2 tab2 tab2_eq tree2 cert2 1 tree2_ok tree2_depth cert2_ok cert2_bound

/-! ### `n = 3` -/

noncomputable def tab3 : Tab where
  q := [[0x7ffffff, 0x4462311, 0x4912449], [0x4462311, 0x7ffffff, 0x7007007], [0x4912449, 0x7007007, 0x7ffffff]]
  np := [0x328d8a6, 0xb98ce8, 0x6e8bb0]
  full := 0x7ffffff

noncomputable def tree3 : RT :=
  .ask 0 1 (.leaf 1) (.ask 2 0 (.leaf 3) (.ask 2 1 (.leaf 3) (.leaf 0)))

noncomputable def cert3_0 : BT :=
  .node
  (.node
   (.leaf ⟨3, [], 0x420000200000040200020000002040002⟩)
   (.leaf ⟨1, [32, 33], 0x420000400000042000040000004200005⟩))
  (.leaf ⟨2, [33], 0x420000200000042000040000002400004⟩)


noncomputable def cert3 : BT :=
  cert3_0

theorem cert3_0_ok : cert3_0.all (entryOK (n := 3) tab3 cert3) = true := by
  decide +kernel


theorem cert3_ok : cert3.all (entryOK (n := 3) tab3 cert3) = true :=
  cert3_0_ok

theorem np3_0 : npMask 3 0 = tab3.np.getD 0 0 := by decide +kernel

theorem np3_1 : npMask 3 1 = tab3.np.getD 1 0 := by decide +kernel

theorem np3_2 : npMask 3 2 = tab3.np.getD 2 0 := by decide +kernel

theorem q3_eq : (mkTab 3).q = tab3.q := by decide +kernel

theorem full3_eq : (mkTab 3).full = tab3.full := by decide +kernel

theorem tab3_eq : mkTab 3 = tab3 :=
  tab_eq_of 3 tab3 q3_eq
    (np_eq_of 3 _ rfl (fun a ha => by
      interval_cases a
      · exact np3_0
      · exact np3_1
      · exact np3_2))
    full3_eq

theorem tree3_ok : checkT tab3 (tree3.toTree 3) tab3.full = true := by decide +kernel

theorem tree3_depth : (tree3.toTree 3).depth = 3 := by decide +kernel

theorem cert3_bound : 3 ≤ (cert3.get 0).bound := by decide +kernel

theorem L3_three : L3 3 = 3 :=
  L3_eq 3 tab3 tab3_eq tree3 cert3 3 tree3_ok tree3_depth cert3_ok cert3_bound

/-! ### `n = 4` -/

noncomputable def tab4 : Tab where
  q := [[0x1ffffffffffffffffffff, 0x11188c46231188c462311, 0x12449126489224c912449, 0x124924912492491249249], [0x11188c46231188c462311, 0x1ffffffffffffffffffff, 0x1c01c01f803803f007007, 0x1c0e070070381c01c0e07], [0x12449126489224c912449, 0x1c01c01f803803f007007, 0x1ffffffffffffffffffff, 0x1ff0000001ff0000001ff], [0x124924912492491249249, 0x1c0e070070381c01c0e07, 0x1ff0000001ff0000001ff, 0x1ffffffffffffffffffff]]
  np := [0xdb74319d16d173185db6, 0x3f531b14dc7651b195f8, 0x11f2fd17701dd17e9f10, 0x115d97fcb01a7fd37510]
  full := 0x1ffffffffffffffffffff

noncomputable def tree4 : RT :=
  .ask 0 1 (.ask 0 2 (.leaf 1) (.ask 0 3 (.leaf 1) (.ask 3 2 (.leaf 0) (.leaf 1)))) (.ask 2 0 (.ask 2 3 (.leaf 3) (.ask 3 1 (.leaf 0) (.leaf 3))) (.ask 3 0 (.ask 2 1 (.leaf 0) (.leaf 4)) (.ask 3 2 (.leaf 4) (.leaf 2))))

noncomputable def cert4_0 : BT :=
  .node
  (.node
   (.node
    (.leaf ⟨4, [], 0x6420000200000624000020000060420002000004260000200000406200020000020640002⟩)
    (.leaf ⟨1, [48, 49, 50], 0x6420000800000642000080000064200008000006420000900000642000090000064200009⟩))
   (.node
    (.leaf ⟨2, [49, 50], 0x6420000400000642000040000064200008000006042000d000006420000a000006240000a⟩)
    (.leaf ⟨1, [272, 48], 0x6420000d000006420000c000006420000c000006420000d000006420000d000006420000d⟩)))
  (.node
   (.node
    (.leaf ⟨3, [50], 0x6420000200000642000040000064020004000004620000400000460200040000064200006⟩)
    (.leaf ⟨1, [32, 49, 50], 0x6420000a000006420000a000006420000b000006420000b000006420000a000006420000b⟩))
   (.leaf ⟨2, [16, 50], 0x64200006000006240000a000006042000a000004260000a000004062000a0000064200006⟩))


noncomputable def cert4 : BT :=
  cert4_0

theorem cert4_0_ok : cert4_0.all (entryOK (n := 4) tab4 cert4) = true := by
  decide +kernel


theorem cert4_ok : cert4.all (entryOK (n := 4) tab4 cert4) = true :=
  cert4_0_ok

theorem np4_0 : npMask 4 0 = tab4.np.getD 0 0 := by decide +kernel

theorem np4_1 : npMask 4 1 = tab4.np.getD 1 0 := by decide +kernel

theorem np4_2 : npMask 4 2 = tab4.np.getD 2 0 := by decide +kernel

theorem np4_3 : npMask 4 3 = tab4.np.getD 3 0 := by decide +kernel

theorem q4_eq : (mkTab 4).q = tab4.q := by decide +kernel

theorem full4_eq : (mkTab 4).full = tab4.full := by decide +kernel

theorem tab4_eq : mkTab 4 = tab4 :=
  tab_eq_of 4 tab4 q4_eq
    (np_eq_of 4 _ rfl (fun a ha => by
      interval_cases a
      · exact np4_0
      · exact np4_1
      · exact np4_2
      · exact np4_3))
    full4_eq

theorem tree4_ok : checkT tab4 (tree4.toTree 4) tab4.full = true := by decide +kernel

theorem tree4_depth : (tree4.toTree 4).depth = 4 := by decide +kernel

theorem cert4_bound : 4 ≤ (cert4.get 0).bound := by decide +kernel

theorem L3_four : L3 4 = 4 :=
  L3_eq 4 tab4 tab4_eq tree4 cert4 4 tree4_ok tree4_depth cert4_ok cert4_bound

/-! ### `n = 5` -/

noncomputable def tab5 : Tab where
  q := [[0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x446231188c46231188c46231188c46231188c46231188c46231188c462311, 0x491244992248932449126489224c91244992248932449126489224c912449, 0x4924924492492449249264924922492492249249324924912492491249249, 0x4924924924924924924912492492492492492492449249249249249249249], [0x446231188c46231188c46231188c46231188c46231188c46231188c462311, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007, 0x70381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07, 0x70381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07], [0x491244992248932449126489224c91244992248932449126489224c912449, 0x7007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7fc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ff, 0x7fc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ff], [0x4924924492492449249264924922492492249249324924912492491249249, 0x70381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07, 0x7fc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7ffffff000000000000000000007ffffff000000000000000000007ffffff], [0x4924924924924924924912492492492492492492449249249249249249249, 0x70381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07, 0x7fc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ff, 0x7ffffff000000000000000000007ffffff000000000000000000007ffffff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]
  np := [0x36d96da659b5dcda772d9966d771b6db6c775b34cda772d9dd6cd32db4db6, 0xfc5e3e17b1ddc3e773e05ec77731f8fc67771bd03e773e1ddc6f43e3d1f8, 0x3dffe0dd17fc1bf7ec03745ff3fc01fe7fd17601bf7ec1ff45d83ffde00, 0x361bf7d17dffeff6c036ff7fd140145ff7fb601b7fbffdf45f7ec36000, 0x361b0dbfdfe1b7fbffdf45f7d140145f7d17dffeff6c3fdfed86c36000]
  full := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

noncomputable def tree5 : RT :=
  .ask 0 1 (.ask 0 2 (.leaf 1) (.ask 0 3 (.leaf 1) (.ask 0 4 (.leaf 1) (.ask 4 3 (.ask 4 2 (.leaf 5) (.leaf 0)) (.leaf 0))))) (.ask 2 3 (.ask 2 4 (.leaf 3) (.ask 2 0 (.leaf 3) (.ask 2 1 (.leaf 3) (.leaf 0)))) (.ask 4 2 (.ask 4 0 (.leaf 5) (.ask 4 1 (.leaf 5) (.leaf 0))) (.ask 0 4 (.ask 0 3 (.leaf 1) (.leaf 0)) (.ask 1 3 (.ask 1 4 (.leaf 2) (.leaf 0)) (.leaf 0)))))

noncomputable def cert5_0 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [], 0x864200002000084620000200008264000020000806420002000064820000200006284000020000608420002000042860000200004086200020000208640002⟩)
      (.leaf ⟨2, [272, 32, 48, 64], 0x42086002f000062084002f00008642000200000864200020000082064002f00008642000200000864200020000086420002000008642000200000864200021⟩))
     (.leaf ⟨2, [33, 49, 66, 67], 0x864200010000086420001000006408200190000864200022000082064001900008642000100000682400022000086420001000004826000220000264800022⟩))
    (.node
     (.node
      (.leaf ⟨3, [65, 66, 67], 0x864200008000086420000800008642000080000642800021000028064001700004806200170000864200012000068042001700008462000120000826400012⟩)
      (.leaf ⟨1, [272, 32, 48, 66, 67], 0x864200028000086420002800008642000290000864200029000086420002900008642000280000864200028000086420002800008642000280000864200029⟩))
     (.leaf ⟨2, [272, 48, 64], 0x864200024000048620002600008642000180000864200018000046820002600008642000180000864200018000086420002000008642000200000864200019⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [66, 67], 0x864200004000086420000400008642000080000864020008000082064000f000086420000a000086402000a000084620000a000084602000a000086420000c⟩)
      (.leaf ⟨1, [272, 48, 64, 67], 0x864200024000086420002500008642000240000864200024000086420002500008642000240000864200024000086420002500008642000250000864200025⟩))
     (.leaf ⟨2, [32, 49, 66, 67], 0x864200014000086420001400000468200270000264800027000082064002100008642000140000680420022000048260002200008642000140000864200029⟩))
    (.node
     (.node
      (.leaf ⟨3, [16, 66, 67], 0x86420000c000086420000c00008264000120000806420012000020864001b0000682400014000068042001400004826000140000480620014000086420000c⟩)
      (.leaf ⟨1, [272, 306, 64, 66], 0x86420002c000086420002c000086420002c000086420002c000086420002d000086420002d000086420002d000086420002d000086420002d000086420002d⟩))
     (.leaf ⟨2, [272, 32, 66, 67], 0x86420001c000086420001c000068420002a000068420002a000086420002f00008642000280000864200028000086420001c000086420001c000086420001d⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [67], 0x864200002000086420000400008624000040000860420004000068420000400006824000040000680420004000086420000600008640200060000862040006⟩)
      (.leaf ⟨1, [64, 33, 49, 66, 67], 0x864200022000086420002200008642000230000864200022000086420002300008642000220000864200023000086420002200008642000230000864200023⟩))
     (.leaf ⟨2, [48, 65, 66, 67], 0x864200012000086420001200008642000120000642800021000028064002700004806200270000864200012000060842001d00008640200220000862040022⟩))
    (.node
     (.node
      (.leaf ⟨3, [49, 66, 67], 0x86420000a000086420000a000064082001900008640200120000820640019000086420000a0000682040012000086420001000008642000140000682400014⟩)
      (.leaf ⟨1, [272, 32, 48, 50, 67], 0x86420002a000086420002b000086420002b000086420002b000086420002a000086420002a000086420002a000086420002a000086420002a000086420002b⟩))
     (.leaf ⟨2, [272, 32, 67], 0x86420001a000086420001c00006842000260000684200026000068420001c00008642000260000864200026000086420001a000086420001a000086420001b⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [33, 67], 0x864200006000084620000a000082640000a000086042000c000064820000a000062840000a000068042000c0000864200006000042086000c000024086000c⟩)
      (.leaf ⟨1, [272, 32, 48, 67], 0x864200026000086420002700008642000270000864200027000086420002700008642000260000864200026000086420002600008642000260000864200027⟩))
     (.leaf ⟨2, [272, 48, 67], 0x864200016000084620001c00008642000240000864200024000084620001e00008642000160000864200016000086420002600008642000260000864200017⟩))
    (.node
     (.node
      (.leaf ⟨3, [272, 64], 0x6842000160000486200016000086420000e000086420000e000064820001a0000864200018000086420001800008462000180000846200018000086420000f⟩)
      (.leaf ⟨1, [272, 306, 32, 66], 0x86420002e000086420002e000086420002f000086420002f000086420002f000086420002e000086420002e000086420002e000086420002e000086420002f⟩))
     (.leaf ⟨2, [272, 32, 50, 66], 0x48620002d000086420001e000064820002a000064820002a000086420001e000084620002a000084620002a000086420001e000086420001e000086420001f⟩))))


noncomputable def cert5 : BT :=
  cert5_0

theorem cert5_0_ok : cert5_0.all (entryOK (n := 5) tab5 cert5) = true := by
  decide +kernel


theorem cert5_ok : cert5.all (entryOK (n := 5) tab5 cert5) = true :=
  cert5_0_ok

theorem np5_0 : npMask 5 0 = tab5.np.getD 0 0 := by decide +kernel

theorem np5_1 : npMask 5 1 = tab5.np.getD 1 0 := by decide +kernel

theorem np5_2 : npMask 5 2 = tab5.np.getD 2 0 := by decide +kernel

theorem np5_3 : npMask 5 3 = tab5.np.getD 3 0 := by decide +kernel

theorem np5_4 : npMask 5 4 = tab5.np.getD 4 0 := by decide +kernel

theorem q5_eq : (mkTab 5).q = tab5.q := by decide +kernel

theorem full5_eq : (mkTab 5).full = tab5.full := by decide +kernel

theorem tab5_eq : mkTab 5 = tab5 :=
  tab_eq_of 5 tab5 q5_eq
    (np_eq_of 5 _ rfl (fun a ha => by
      interval_cases a
      · exact np5_0
      · exact np5_1
      · exact np5_2
      · exact np5_3
      · exact np5_4))
    full5_eq

theorem tree5_ok : checkT tab5 (tree5.toTree 5) tab5.full = true := by decide +kernel

theorem tree5_depth : (tree5.toTree 5).depth = 6 := by decide +kernel

theorem cert5_bound : 6 ≤ (cert5.get 0).bound := by decide +kernel

theorem L3_five : L3 5 = 6 :=
  L3_eq 5 tab5 tab5_eq tree5 cert5 6 tree5_ok tree5_depth cert5_ok cert5_bound

/-! ### `n = 6` -/

noncomputable def tab6 : Tab where
  q := [[0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x11188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311, 0x12449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c912449, 0x12492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c924924492492449249264924922492492249249324924912492491249249, 0x12492492492492492492449249249249249249249124924924924924924926492492492492492492489249249249249249249224924924924924924924c924924924924924924912492492492492492492449249249249249249249, 0x124924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249], [0x11188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1c01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007, 0x1c0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07, 0x1c0e070381c0e070381c01c0e070381c0e070381c01c0e070381c0e070381f81c0e070381c0e070380381c0e070381c0e070380381c0e070381c0e0703f0381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07, 0x1c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07], [0x12449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c912449, 0x1c01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1ff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ff, 0x1ff00003fe00007fc0000007fc0000ff80001ff0000001ff00003fe00007fffe00007fc0000ff8000000ff80001ff00003fe0000003fe00007fc0000ffffc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ff, 0x1ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff], [0x12492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c924924492492449249264924922492492249249324924912492491249249, 0x1c0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07, 0x1ff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ff, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1ffffffc00000000000000000001ffffffc00000000000000000001fffffffffffff800000000000000000003ffffff800000000000000000003fffffffffffff000000000000000000007ffffff000000000000000000007ffffff, 0x1ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff], [0x12492492492492492492449249249249249249249124924924924924924926492492492492492492489249249249249249249224924924924924924924c924924924924924924912492492492492492492449249249249249249249, 0x1c0e070381c0e070381c01c0e070381c0e070381c01c0e070381c0e070381f81c0e070381c0e070380381c0e070381c0e070380381c0e070381c0e0703f0381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07, 0x1ff00003fe00007fc0000007fc0000ff80001ff0000001ff00003fe00007fffe00007fc0000ff8000000ff80001ff00003fe0000003fe00007fc0000ffffc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ff, 0x1ffffffc00000000000000000001ffffffc00000000000000000001fffffffffffff800000000000000000003ffffff800000000000000000003fffffffffffff000000000000000000007ffffff000000000000000000007ffffff, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x1ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff], [0x124924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249, 0x1c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x1ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff, 0x1ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff, 0x1ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]
  np := [0xdb6db6db6e96536d94d66dba594e9b69b1946c5336d94d6651b14cd6536d9b6e9653a6da6c651b14ce9b69b2db6db69b2db2e651b14c6cb6cb94d2edb36d94d6651b14cd6536d9946c531b2db2e534bb6cd6536d94d2edb6db6db6, 0x3f1f8fc7ea7170fc5c7c1fa9c5ca7e3b185cc6740fc5c7c17319d07c747e07ea71729f8ec617319d0a7e3b1b8fc7e3b1b8fca17319d0c6e3f29d1cafc0fc5c7c17319d07c747e05cc67431b8fca7472bf07c747e1d1cafc7e3f1f8, 0xffffc21e5ff007dff408797fcbb807f83745d8007dff40dd17605ff7c0021e5ff2ee01fe0dd1760bb807fbfe00ffbfc03ba0dd1760ff00ee9ff4f08007dff40dd17605ff7c003745d83fc03ba7fd3c205ff7c01ff4f087fffe00, 0x8007ffe5f7ffffdf4082ec37e580517fdfed8004365ff7d17dff4d840020bb0df960145ff7fb60bbffbfe000000ffbffba0dbfdff4500d3f61ba08004365ff7d17dff4d840036ff7fd14034fd86e8205f7ffffdf4fffc002000, 0x800420bb0d804365ffff97dfe580517df45f7ffffdf4ff7fb61f4d840020bb0daeffeff0dbfdffe580516000000d14034fff7fb61feffeeb61ba08004365f0dbfdfe5f7ffffdf45f7d14034ff7d3ffff4d840361ba084002000, 0x800420bb0d804365f082ec36bbffbfc36ff7f804365f0dbfdfe5f7ffffffe5f7f960145f7d17dfe580516000000d14034ff7d17df4500d3fdf4fffffffdf4ff7fb61f4d8403fdfed87fbffbad86e821f4d840361ba084002000]
  full := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

noncomputable def tree6 : RT :=
  .ask 0 1 (.ask 0 2 (.ask 0 3 (.leaf 1) (.ask 0 4 (.leaf 1) (.ask 0 5 (.leaf 1) (.ask 5 4 (.ask 5 3 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.ask 0 3 (.ask 0 4 (.leaf 1) (.ask 0 5 (.leaf 1) (.ask 5 4 (.ask 5 2 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.ask 0 4 (.ask 0 5 (.leaf 1) (.ask 5 3 (.ask 5 2 (.leaf 0) (.leaf 1)) (.leaf 1))) (.ask 0 5 (.ask 4 3 (.ask 4 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.ask 5 4 (.ask 5 3 (.leaf 6) (.ask 5 2 (.leaf 6) (.leaf 0))) (.ask 3 2 (.leaf 4) (.leaf 0))))))) (.ask 2 3 (.ask 2 4 (.leaf 3) (.ask 2 5 (.leaf 3) (.ask 2 0 (.ask 5 4 (.ask 5 1 (.leaf 0) (.leaf 3)) (.leaf 3)) (.ask 2 1 (.ask 5 4 (.ask 5 0 (.leaf 0) (.leaf 3)) (.leaf 3)) (.ask 5 4 (.leaf 6) (.leaf 0)))))) (.ask 4 2 (.ask 4 5 (.leaf 5) (.ask 4 0 (.ask 5 3 (.ask 5 1 (.leaf 0) (.leaf 5)) (.leaf 5)) (.ask 4 1 (.ask 5 3 (.ask 5 0 (.leaf 0) (.leaf 5)) (.leaf 5)) (.ask 5 3 (.leaf 6) (.leaf 0))))) (.ask 5 0 (.ask 5 4 (.leaf 6) (.ask 5 2 (.ask 1 4 (.ask 1 3 (.leaf 0) (.leaf 6)) (.leaf 6)) (.ask 5 3 (.leaf 6) (.ask 1 4 (.leaf 2) (.leaf 0))))) (.ask 5 2 (.ask 5 1 (.ask 4 3 (.ask 4 0 (.leaf 0) (.leaf 6)) (.leaf 6)) (.ask 4 3 (.leaf 5) (.leaf 0))) (.ask 4 5 (.ask 4 1 (.leaf 5) (.ask 4 3 (.leaf 5) (.leaf 0))) (.ask 1 3 (.leaf 2) (.ask 3 0 (.leaf 4) (.leaf 0))))))))

noncomputable def cert6_0 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨8, [], 0xa864200002000a684200002000a486200002000a286400002000a08642000200086a420000200084a620000200082a640000200080a642000200064a820000200062a840000200060a842000200042a860000200040a862000200020a8640002⟩)
      (.leaf ⟨1, [272, 48, 64, 80, 83, 84], 0xa864200080000a864200080000a864200081000a864200080000a864200080000a864200081000a864200081000a864200080000a864200080000a864200081000a864200080000a864200080000a864200081000a864200081000a864200081⟩))
     (.leaf ⟨3, [272, 32, 50, 82, 84], 0xa86420004000048a620006d000a86420004000086a420006200086a42000620008a64200054000a684200075000a648200058000a648200058000a864200040000a846200060000a846200060000a864200040000a864200040000a864200041⟩))
    (.node
     (.node
      (.leaf ⟨4, [272, 64, 80], 0xa86420002e0006a842000340004a86200034000a864200020000a86420002000068a420003400048a6200034000a864200020000a86420002000064a8200042000a864200038000a864200038000a846200038000a846200038000a864200021⟩)
      (.leaf ⟨1, [272, 289, 323, 48], 0xa8642000a1000a8642000a1000a8642000a1000a8642000a1000a8642000a1000a8642000a1000a8642000a0000a8642000a0000a8642000a0000a8642000a0000a8642000a0000a8642000a0000a8642000a1000a8642000a1000a8642000a1⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 83, 84], 0xa864200060000a86420006000068a420009b0008a6420008e0008a6420008e0004a8620009b000a864200086000a68420008a000a68420008a000a864200060000a864200060000a864200060000a864200060000a864200060000a864200061⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨5, [272, 80], 0x8a6420001e0006a8420001e0004a8620001e000a864200010000a86420001000086a420002200084a6200022000a864200020000a86420002000064a8200022000a684200020000a684200020000a486200020000a486200020000a864200011⟩)
      (.leaf ⟨1, [272, 32, 48, 64, 80, 84], 0xa864200090000a864200091000a864200091000a864200090000a864200090000a864200091000a864200091000a864200090000a864200090000a864200091000a864200090000a864200090000a864200090000a864200090000a864200091⟩))
     (.leaf ⟨2, [272, 48, 64, 67, 84], 0xa86420005000084a6200099000a4862000600008a642000800008a64200080000a864200050000a486200084000a864200050000a864200050000a486200062000a864200050000a864200050000a864200068000a864200068000a864200051⟩))
    (.node
     (.leaf ⟨3, [272, 48, 83, 84], 0xa864200030000a864200030000a84620003a0008a642000500008a64200050000a4862000710008a4620003c000a864200036000a864200036000a846200040000a864200030000a864200030000a864200044000a864200044000a864200031⟩)
     (.leaf ⟨2, [272, 306, 32, 82], 0x8a64200072000a864200070000a864200070000a864200098000a864200098000a864200074000a864200074000a864200076000a864200076000a864200071000a864200070000a864200070000a864200070000a864200070000a864200071⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [82, 83, 84], 0xa864200008000a864200008000a864200008000a864200014000a8640200140004a2086001f0006a2084001f000a864200016000a8640200160008a2064001f000a684200016000a684020016000a486200016000a486020016000a86420001a⟩)
      (.leaf ⟨1, [272, 32, 48, 64, 82, 83, 84], 0xa864200088000a864200088000a864200088000a864200089000a864200089000a864200089000a864200089000a864200088000a864200088000a864200089000a864200088000a864200088000a864200088000a864200088000a864200089⟩))
     (.leaf ⟨3, [272, 32, 48, 64, 80], 0x6420a800750008420a600750008620a40075000a864200048000a864200048000a420860075000a620840075000a864200048000a864200048000a820640075000a864200048000a864200048000a864200048000a864200048000a864200049⟩))
    (.node
     (.leaf ⟨3, [64, 81, 82, 83, 84], 0xa864200028000a864200028000a864200028000a8642000280008642a0004900042a086004700062a084004700064a0820047000a864200028000802a640041000804a620041000a86042004e000806a420041000a84062004e000a82064004e⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 67, 84], 0xa8642000680008420a6009b000a84620008a0008a642000920008a64200092000a8642000680006a8420009b000a864200068000a864200068000a86420008e000a864200068000a864200068000a864200068000a864200068000a864200069⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [49, 66, 83, 84], 0xa864200018000a8642000180002680a400350004860a20035000a86042002a000a420860039000a8642000180008a2640002600062a48000450006a48200026000a86420001800084a2600045000a8604200370006a2840003d0008a4620003d⟩)
      (.leaf ⟨1, [272, 306, 32, 80, 82], 0xa864200099000a864200098000a864200098000a864200098000a864200098000a864200099000a864200099000a864200099000a864200099000a864200099000a864200098000a864200098000a864200098000a864200098000a864200099⟩))
     (.leaf ⟨2, [272, 32, 48, 82, 67, 83], 0x64a8200097000a864200058000a86420005800086a420008e00086a420008e000a864200058000a864200082000a64820008a000a64820008a000a864200075000a864200058000a864200058000a864200058000a864200058000a864200059⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 80], 0xa864200052000a6842000520004a86200064000a864200038000a86420003800086a420005200048a6200064000a864200038000a86420003800046a8200064000a864200038000a864200038000a864200048000a864200048000a864200039⟩)
     (.leaf ⟨2, [272, 289, 64, 80], 0x6a842000a10008a642000a3000a864200078000a864200078000a864200078000a8642000a3000a864200078000a864200078000a864200078000a86420007a000a86420007a000a86420007a000a864200079000a864200079000a864200079⟩))))

noncomputable def cert6_1 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [83, 84], 0xa864200004000a864200004000a864200008000a862400008000a860420008000a420860011000a86420000a000a86240000a000a86042000a000a68420000a000a68240000a000a68042000a000a86420000c000a86402000c000a86204000c⟩)
      (.leaf ⟨1, [272, 32, 48, 50, 67, 83], 0xa864200085000a864200084000a864200085000a864200085000a864200085000a864200084000a864200085000a864200085000a864200085000a864200084000a864200084000a864200084000a864200084000a864200084000a864200085⟩))
     (.leaf ⟨3, [272, 32, 48, 83, 84], 0xa864200044000a864200044000a8642000560008a642000680008a64200068000a486200077000a86420005c000a864200066000a864200066000a864200060000a864200044000a864200044000a864200044000a864200044000a864200045⟩))
    (.node
     (.leaf ⟨4, [272, 32, 83, 84], 0xa864200024000a864200024000a86420003a00086a420004600086a4200046000a48620004b000a86420003c000a684200044000a684200044000a68420003c000a864200044000a864200044000a864200024000a864200024000a864200025⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 84], 0xa864200064000a864200066000a846200066000a864200090000a864200090000a864200068000a846200068000a864200064000a864200064000a86420008c000a864200064000a864200064000a864200064000a864200064000a864200065⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [81, 82, 83, 84], 0xa864200014000a864200014000a864200014000a8642000140008642a0004900042a086003300062a084003300064a0820033000a86420002800082a064003300084a0620033000a68420002800086a0420033000a486200028000a286400028⟩)
      (.leaf ⟨1, [272, 306, 64, 66, 84], 0xa864200094000a864200095000a864200095000a864200095000a864200095000a864200094000a864200094000a864200094000a864200094000a864200095000a864200095000a864200095000a864200095000a864200095000a864200095⟩))
     (.leaf ⟨2, [272, 32, 50, 66, 83, 84], 0xa864200054000a86420005400086a420007500086a420008200086a42000820004a8620006d000a864200054000a684200086000a684200086000a864200054000a864200086000a864200086000a864200054000a864200054000a864200055⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 84], 0xa864200034000a864200036000a486200044000a864200052000a864200052000a864200050000a486200046000a864200034000a864200034000a48620005a000a864200034000a864200034000a864200064000a864200064000a864200035⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 82], 0x64a820009f000a864200074000a864200074000a86420009a000a86420009a000a864200074000a8642000740008a6420009a0008a6420009a000a864200075000a864200074000a864200074000a864200074000a864200074000a864200075⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [33, 83, 84], 0xa86420000c000a86420000c000a486200016000a286400016000a86042001a00042a08600230008a462000180008a26400018000a86042001c0006a482000180006a28400018000a68042001c000a86420000c000a862400025000a864200025⟩)
      (.leaf ⟨1, [272, 32, 48, 64, 50, 84], 0xa86420008c000a86420008d000a86420008d000a86420008d000a86420008d000a86420008d000a86420008d000a86420008c000a86420008c000a86420008c000a86420008c000a86420008c000a86420008c000a86420008c000a86420008d⟩))
     (.leaf ⟨2, [65, 81, 66, 82, 67, 83], 0x6420a80039000a86420004c000a86420004c000a86420004c000a86420007c000a86420004c000a86420004c000a86420004c0008a6420007c0002a806400370004a80620037000a86420007e0006a80420037000a84620007e000a82640007e⟩))
    (.node
     (.leaf ⟨3, [16, 50, 66, 83, 84], 0xa86420002c000a86420002c0002086a400430004860a200670004862a0006700020a4860043000a86420002c0006a408200670006a42800067000a86420002c0008a406200670008a42600067000a860420067000a862400067000a86420002c⟩)
     (.leaf ⟨2, [272, 306, 80, 66, 82], 0xa86420009f000a86420006c000a86420006c000a86420006c000a86420006c000a86420006c000a86420006c000a864200096000a864200096000a86420006d000a86420009a000a86420009a000a86420009a000a86420009a000a86420006d⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [16, 66, 83, 84], 0xa86420001c000a86420001c0002086a40043000a82640002a000a80642002a00020a4860043000a86420001c0008a2460002a0008a0462002a000a86420002c00084a062004500084a2600045000a680420045000a682400045000a86420001c⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 82, 84], 0xa86420009c000a86420009c000a86420009c000a86420009d000a86420009d000a86420009d000a86420009d000a86420009c000a86420009c000a86420009d000a86420009c000a86420009c000a86420009c000a86420009c000a86420009d⟩))
     (.leaf ⟨2, [272, 32, 48, 66, 83, 84], 0xa86420005c000a86420005c00068a420009b0008a4620008a0008a4620008a0004a8620009b000a86420005c000a86420008a000a86420008a000a864200086000a86420005c000a86420005c000a86420005c000a86420005c000a86420005d⟩))
    (.node
     (.leaf ⟨3, [272, 32, 66, 83, 84], 0xa86420003c000a86420003c00086a420007500086a420005800086a42000580004a8620006d000a86420003c000a684200060000a684200060000a864200054000a86420005c000a86420005c000a86420003c000a86420003c000a86420003d⟩)
     (.leaf ⟨1, [80, 65, 81, 66, 82, 67, 83], 0xa86420007d000a86420007c000a86420007c000a86420007c000a86420007c000a86420007c000a86420007c000a86420007c000a86420007d000a86420007d000a86420007d000a86420007d000a86420007d000a86420007d000a86420007d⟩))))

noncomputable def cert6_2 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨7, [84], 0xa864200002000a864200004000a846200004000a826400004000a8064200040008a642000040008a462000040008a264000040008a06420004000a864200006000a862400006000a860420006000a842600006000a840620006000a820640006⟩)
      (.leaf ⟨1, [272, 32, 48, 66, 82, 67, 83], 0xa864200083000a864200082000a864200082000a864200083000a864200083000a864200082000a864200082000a864200083000a864200083000a864200083000a864200082000a864200082000a864200082000a864200082000a864200083⟩))
     (.leaf ⟨3, [272, 32, 48, 84], 0xa864200042000a864200044000a8462000440008a642000640008a642000640008a642000440008a46200044000a864200064000a864200064000a86420005e000a864200042000a864200042000a864200042000a864200042000a864200043⟩))
    (.node
     (.node
      (.leaf ⟨4, [272, 48, 84], 0xa864200022000a864200030000a8462000240008a642000340008a642000340008a642000300008a46200024000a864200034000a864200034000a84620003e000a864200022000a864200022000a864200042000a864200042000a864200023⟩)
      (.leaf ⟨1, [272, 289, 323, 48, 80], 0xa8642000a3000a8642000a3000a8642000a2000a8642000a2000a8642000a2000a8642000a3000a8642000a2000a8642000a2000a8642000a2000a8642000a2000a8642000a2000a8642000a2000a8642000a3000a8642000a3000a8642000a3⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 66, 83], 0xa864200086000a86420006200068a420009b000846a20008e000846a20008e0004a8620009b000a864200062000a64820008e000a64820008e000a864200062000a864200062000a864200062000a864200062000a864200062000a864200063⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [50, 66, 83, 84], 0xa864200012000a8642000120008620a40021000a864200026000a864020026000a420860021000a8642000120008a462000260008a46020026000a8642000120006a482000260006a48020026000486a200026000486a020026000a86420002c⟩)
      (.leaf ⟨1, [272, 32, 48, 64, 80, 83, 84], 0xa864200092000a864200092000a864200093000a864200092000a864200092000a864200093000a864200093000a864200092000a864200092000a864200093000a864200092000a864200092000a864200092000a864200092000a864200093⟩))
     (.leaf ⟨2, [272, 48, 64, 80, 84], 0xa864200052000a8642000800004a86200068000a864200052000a8642000520008a6420008000048a6200068000a864200052000a86420005200046a820008c000a864200052000a864200052000a864200090000a864200090000a864200053⟩))
    (.node
     (.leaf ⟨3, [272, 48, 67, 83], 0x64a820006b000a864200032000a48620004000086a420005000086a4200050000a86420003200084a6200040000a684200050000a684200050000a864200075000a864200032000a864200032000a864200046000a864200046000a864200033⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 84], 0xa864200072000820a6400a3000820a6400a30008a6420009c0008a6420009c000a864200072000a864200072000a6482000a3000a6482000a3000a864200073000a864200072000a864200072000a864200072000a864200072000a864200073⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [66, 83, 84], 0xa86420000a000a86420000a0008620a40021000a862400016000a860420016000a420860021000a86420000a0008a426000160008a40620016000a864200012000a864200018000a8640200180008a462000180008a46020018000a86420001c⟩)
      (.leaf ⟨1, [272, 32, 48, 64, 66, 83, 84], 0xa86420008a000a86420008a000a86420008b000a86420008b000a86420008b000a86420008b000a86420008a000a86420008a000a86420008a000a86420008b000a86420008a000a86420008a000a86420008a000a86420008a000a86420008b⟩))
     (.leaf ⟨3, [272, 306, 64, 82], 0xa86420006e000a86420004a000a86420004a000a82064006c000a82064006c0008a6420006c0008a6420006c000a86420004a000a86420004a000a86420004b000a864200076000a864200076000a864200076000a864200076000a86420004b⟩))
    (.node
     (.leaf ⟨3, [48, 65, 82, 83, 84], 0xa86420002a000a86420002a000a86420002a0000684a200650002864a000650004a2086006500060a2840045000a86420002a0004a6280006900082a06400450004a80620069000a86420002a00060a842006100082a6400061000a486200057⟩)
     (.leaf ⟨2, [272, 306, 80, 82], 0x8a64200094000a86420006a000a86420006a000a86420006a000a86420006a000a86420006c000a86420006c000a82064006c000a82064006c000a86420006b000a864200098000a864200098000a864200098000a864200098000a86420006b⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [16, 82, 83, 84], 0xa86420001a000a86420001a000a86420001a000a286400028000a086420028000204a86003f000206a84003f00064a082004700064a2800047000208a64003f00084a062004700084a260004700086a042004700086a2400047000a86420001a⟩)
      (.leaf ⟨1, [272, 306, 32, 80, 66, 82], 0xa86420009b000a86420009a000a86420009a000a86420009a000a86420009a000a86420009a000a86420009a000a86420009b000a86420009b000a86420009b000a86420009a000a86420009a000a86420009a000a86420009a000a86420009b⟩))
     (.leaf ⟨2, [272, 32, 48, 66, 83], 0xa86420005c000a86420005a000a84620005800084a620008c00084a620008c0008a64200058000a86420005a000a68420008c000a68420008c000a864200062000a86420005a000a86420005a000a86420005a000a86420005a000a86420005b⟩))
    (.node
     (.leaf ⟨3, [272, 32, 82, 83, 84], 0xa86420003a000a86420003a000a86420003a000864a20007b000864a20007b000a48620006f0006a84200073000a684200056000a6842000560008a64200073000a864200056000a864200056000a86420003a000a86420003a000a86420003b⟩)
     (.leaf ⟨2, [272, 289, 48, 64, 80], 0x6a842000a30008a642000a3000a86420007a000a86420007a000a86420007a000a8642000a3000a86420007a000a86420007a000a86420007a000a86420007a000a86420007a000a86420007a000a86420007b000a86420007b000a86420007b⟩))))

noncomputable def cert6_3 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [50, 84], 0xa864200006000a68420000a000a48620000a000a82640000c000a80642000c00086a420000a00084a620000a0008a2640000c0008a0642000c000a864200006000642a80000c000640a82000c000462a80000c000460a82000c000a86420000e⟩)
      (.leaf ⟨1, [272, 32, 48, 50, 66, 83, 84], 0xa864200086000a864200086000a864200087000a864200087000a864200087000a864200087000a864200086000a864200087000a864200087000a864200086000a864200086000a864200086000a864200086000a864200086000a864200087⟩))
     (.leaf ⟨3, [272, 32, 48, 67, 83], 0x6420a8006d000a864200046000a86420005800086a420006800086a4200068000a8642000460008a64200058000a684200068000a684200068000a864200075000a864200046000a864200046000a864200046000a864200046000a864200047⟩))
    (.node
     (.leaf ⟨3, [81, 50, 66, 83, 84], 0xa864200026000a8642000260008620a40039000a864200026000a86420004e0002a40860035000a8642000260006a4082003700062a4800059000a8642000260008a4062003700082a4600059000a48620004c000a286400057000486a200055⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 83, 84], 0xa864200066000a864200066000a864200088000a864200092000a864200092000a486200077000a86420008a000a864200066000a864200066000a68420008a000a864200066000a864200066000a864200066000a864200066000a864200067⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [65, 82, 83, 84], 0xa864200016000a864200016000a8642000160008640a20039000a8640200280004a208600350006a20840035000a86420001600064a280004700082a0640031000a862400026000a86420002a000a842600026000a84620002a000a64820003b⟩)
      (.leaf ⟨1, [272, 306, 64, 80, 66, 82], 0xa864200097000a864200096000a864200096000a864200096000a864200096000a864200096000a864200096000a864200096000a864200096000a864200097000a864200097000a864200097000a864200097000a864200097000a864200097⟩))
     (.leaf ⟨2, [272, 32, 48, 82, 83, 84], 0xa864200056000a864200056000a864200056000864a20007b000864a20007b000a48620009d000a68420009d000a864200088000a8642000880008a64200073000a864200056000a864200056000a864200056000a864200056000a864200057⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 83, 84], 0xa864200036000a864200036000a486200056000864a200079000864a200079000a486200071000a486200058000a864200036000a864200036000a468200058000a864200036000a864200036000a864200066000a864200066000a864200037⟩)
     (.leaf ⟨2, [272, 306, 32, 64, 82], 0xa86420009c000a864200076000a864200076000a82064009a000a82064009a0008a6420009a0008a6420009a000a864200076000a864200076000a864200077000a864200076000a864200076000a864200076000a864200076000a864200077⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [16, 50, 84], 0xa86420000e000a68420001c000a48620001c000a28064001c000a08264001c00086a420001c00084a620001c00082a064001c00080a264001c000a86420000e0006240a8001c0006042a8001c0004260a8001c0004062a8001c000a86420000e⟩)
      (.leaf ⟨1, [272, 32, 48, 64, 50, 67, 84], 0xa86420008e000a86420008f000a86420008e000a86420008f000a86420008f000a86420008e000a86420008f000a86420008e000a86420008e000a86420008e000a86420008e000a86420008e000a86420008e000a86420008e000a86420008f⟩))
     (.leaf ⟨2, [80, 81, 50, 66, 83, 84], 0xa86420004e000a86420004e0008620a40049000a86420004e000a86420004e00020a4860047000a86420004e00060a482005900062a4800059000a86420004e00080a462005900082a4600059000a48620007c000a48602007c000486a200055⟩))
    (.node
     (.leaf ⟨3, [272, 64, 80, 84], 0xa86420002e0006a842000500004a86200050000a86420002e000a86420002e00068a420005000048a6200050000a86420002e000a86420002e00064a820005e000a864200052000a864200052000a846200052000a846200052000a86420002f⟩)
     (.leaf ⟨2, [272, 306, 64, 82, 84], 0xa86420006e000a86420006e000a86420006e000864a2000a3000864a2000a3000a2086400a3000a2086400a3000a86420006e000a86420006e000a86420006f000a86420009c000a86420009c000a86420009c000a86420009c000a86420006f⟩)))
   (.node
    (.node
     (.node
      (.leaf ⟨4, [272, 64, 84], 0xa86420001e000a684200030000a486200030000a86420002e000a86420002e000a684200032000a486200032000a86420001e000a86420001e00064a820003e000a864200034000a864200034000a846200034000a846200034000a86420001f⟩)
      (.leaf ⟨1, [272, 306, 340, 64, 66], 0xa86420009f000a86420009e000a86420009e000a86420009e000a86420009e000a86420009e000a86420009e000a86420009e000a86420009e000a86420009f000a86420009f000a86420009f000a86420009f000a86420009f000a86420009f⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 84], 0xa86420005e000a864200060000a8462000600008a6420008c0008a6420008c0008a642000600008a46200060000a86420008c000a86420008c000a86420005e000a86420005e000a86420005e000a86420005e000a86420005e000a86420005f⟩))
    (.node
     (.leaf ⟨3, [272, 32, 50, 84], 0xa86420003e000a68420003c000a86420004000086a420005a00086a420005a00086a420003c0008a64200040000a68420005a000a68420005a000a86420003e000a86420005e000a86420005e000a86420003e000a86420003e000a86420003f⟩)
     (.leaf ⟨1, [48, 65, 81, 66, 82, 67, 83], 0xa86420007f000a86420007e000a86420007e000a86420007e000a86420007f000a86420007e000a86420007e000a86420007e000a86420007f000a86420007f000a86420007f000a86420007e000a86420007f000a86420007f000a86420007f⟩))))


noncomputable def cert6 : BT :=
  .node
  (.node
   (cert6_0)
   (cert6_1))
  (.node
   (cert6_2)
   (cert6_3))

theorem cert6_0_ok : cert6_0.all (entryOK (n := 6) tab6 cert6) = true := by
  decide +kernel

theorem cert6_1_ok : cert6_1.all (entryOK (n := 6) tab6 cert6) = true := by
  decide +kernel

theorem cert6_2_ok : cert6_2.all (entryOK (n := 6) tab6 cert6) = true := by
  decide +kernel

theorem cert6_3_ok : cert6_3.all (entryOK (n := 6) tab6 cert6) = true := by
  decide +kernel


theorem cert6_ok : cert6.all (entryOK (n := 6) tab6 cert6) = true :=
  BT.all_node
  (BT.all_node
   (cert6_0_ok)
   (cert6_1_ok))
  (BT.all_node
   (cert6_2_ok)
   (cert6_3_ok))

theorem np6_0 : npMask 6 0 = tab6.np.getD 0 0 := by decide +kernel

theorem np6_1 : npMask 6 1 = tab6.np.getD 1 0 := by decide +kernel

theorem np6_2 : npMask 6 2 = tab6.np.getD 2 0 := by decide +kernel

theorem np6_3 : npMask 6 3 = tab6.np.getD 3 0 := by decide +kernel

theorem np6_4 : npMask 6 4 = tab6.np.getD 4 0 := by decide +kernel

theorem np6_5 : npMask 6 5 = tab6.np.getD 5 0 := by decide +kernel

theorem q6_eq : (mkTab 6).q = tab6.q := by decide +kernel

theorem full6_eq : (mkTab 6).full = tab6.full := by decide +kernel

theorem tab6_eq : mkTab 6 = tab6 :=
  tab_eq_of 6 tab6 q6_eq
    (np_eq_of 6 _ rfl (fun a ha => by
      interval_cases a
      · exact np6_0
      · exact np6_1
      · exact np6_2
      · exact np6_3
      · exact np6_4
      · exact np6_5))
    full6_eq

theorem tree6_ok : checkT tab6 (tree6.toTree 6) tab6.full = true := by decide +kernel

theorem tree6_depth : (tree6.toTree 6).depth = 8 := by decide +kernel

theorem cert6_bound : 8 ≤ (cert6.get 0).bound := by decide +kernel

theorem L3_six : L3 6 = 8 :=
  L3_eq 6 tab6 tab6_eq tree6 cert6 8 tree6_ok tree6_depth cert6_ok cert6_bound

/-! ### `n = 7` -/

noncomputable def tab7 : Tab where
  q := [[0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x446231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311, 0x491244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c912449, 0x492492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c924924492492449249264924922492492249249324924912492491249249, 0x492492492492492492491249249249249249249244924924924924924924992492492492492492492249249249249249249248924924924924924924932492492492492492492449249249249249249249124924924924924924926492492492492492492489249249249249249249224924924924924924924c92492492492492492491249249249249249249244924924924924924924992492492492492492492249249249249249249248924924924924924924932492492492492492492449249249249249249249124924924924924924926492492492492492492489249249249249249249224924924924924924924c924924924924924924912492492492492492492449249249249249249249, 0x4924924924924924924924924924924924924924924924924924924924924492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249264924924924924924924924924924924924924924924924924924924924922492492492492492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249249249249249324924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249, 0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249], [0x446231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007, 0x70381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07, 0x70381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07e070381c0e070381c0e00e070381c0e070381c0e00e070381c0e070381c0fc0e070381c0e070381c01c0e070381c0e070381c01c0e070381c0e070381f81c0e070381c0e070380381c0e070381c0e070380381c0e070381c0e0703f0381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07e070381c0e070381c0e00e070381c0e070381c0e00e070381c0e070381c0fc0e070381c0e070381c01c0e070381c0e070381c01c0e070381c0e070381f81c0e070381c0e070380381c0e070381c0e070380381c0e070381c0e0703f0381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07, 0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381f81c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e00e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070380381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0fc0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07], [0x491244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c91244992248932449126489224c912449, 0x7007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007e00e00fc01c01f803803f007007, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7fc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ff, 0x7fc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ffff80001ff00003fe0000003fe00007fc0000ff8000000ff80001ff00003ffff00003fe00007fc0000007fc0000ff80001ff0000001ff00003fe00007fffe00007fc0000ff8000000ff80001ff00003fe0000003fe00007fc0000ffffc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ffff80001ff00003fe0000003fe00007fc0000ff8000000ff80001ff00003ffff00003fe00007fc0000007fc0000ff80001ff0000001ff00003fe00007fffe00007fc0000ff8000000ff80001ff00003fe0000003fe00007fc0000ffffc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ff, 0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fffe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe0000003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe0000003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003ffff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff, 0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff], [0x492492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c92492449249244924926492492249249224924932492491249249124924992492489249248924924c924924492492449249264924922492492249249324924912492491249249, 0x70381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07e070380381c0e00e0703f0381c01c0e070070381f81c0e00e070380381c0fc0e070070381c01c0e07, 0x7fc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ffff8000000ff8000000ffffc0000007fc0000007fffe0000003fe0000003ffff0000001ff0000001ff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7ffffff000000000000000000007ffffff000000000000000000007ffffffffffffe00000000000000000000ffffffe00000000000000000000fffffffffffffc00000000000000000001ffffffc00000000000000000001fffffffffffff800000000000000000003ffffff800000000000000000003fffffffffffff000000000000000000007ffffff000000000000000000007ffffffffffffe00000000000000000000ffffffe00000000000000000000fffffffffffffc00000000000000000001ffffffc00000000000000000001fffffffffffff800000000000000000003ffffff800000000000000000003fffffffffffff000000000000000000007ffffff000000000000000000007ffffff, 0x7ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001fffffffffffff80000000000001ffffffc0000000000000ffffffe00000000000000000000ffffffe00000000000007ffffff00000000000003ffffff800000000000000000003ffffff80000000000001ffffffc0000000000000fffffffffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff, 0x7ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff], [0x492492492492492492491249249249249249249244924924924924924924992492492492492492492249249249249249249248924924924924924924932492492492492492492449249249249249249249124924924924924924926492492492492492492489249249249249249249224924924924924924924c92492492492492492491249249249249249249244924924924924924924992492492492492492492249249249249249249248924924924924924924932492492492492492492449249249249249249249124924924924924924926492492492492492492489249249249249249249224924924924924924924c924924924924924924912492492492492492492449249249249249249249, 0x70381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07e070381c0e070381c0e00e070381c0e070381c0e00e070381c0e070381c0fc0e070381c0e070381c01c0e070381c0e070381c01c0e070381c0e070381f81c0e070381c0e070380381c0e070381c0e070380381c0e070381c0e0703f0381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07e070381c0e070381c0e00e070381c0e070381c0e00e070381c0e070381c0fc0e070381c0e070381c01c0e070381c0e070381c01c0e070381c0e070381f81c0e070381c0e070380381c0e070381c0e070380381c0e070381c0e0703f0381c0e070381c0e070070381c0e070381c0e070070381c0e070381c0e07, 0x7fc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ffff80001ff00003fe0000003fe00007fc0000ff8000000ff80001ff00003ffff00003fe00007fc0000007fc0000ff80001ff0000001ff00003fe00007fffe00007fc0000ff8000000ff80001ff00003fe0000003fe00007fc0000ffffc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ffff80001ff00003fe0000003fe00007fc0000ff8000000ff80001ff00003ffff00003fe00007fc0000007fc0000ff80001ff0000001ff00003fe00007fffe00007fc0000ff8000000ff80001ff00003fe0000003fe00007fc0000ffffc0000ff80001ff0000001ff00003fe00007fc0000007fc0000ff80001ff, 0x7ffffff000000000000000000007ffffff000000000000000000007ffffffffffffe00000000000000000000ffffffe00000000000000000000fffffffffffffc00000000000000000001ffffffc00000000000000000001fffffffffffff800000000000000000003ffffff800000000000000000003fffffffffffff000000000000000000007ffffff000000000000000000007ffffffffffffe00000000000000000000ffffffe00000000000000000000fffffffffffffc00000000000000000001ffffffc00000000000000000001fffffffffffff800000000000000000003ffffff800000000000000000003fffffffffffff000000000000000000007ffffff000000000000000000007ffffff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff, 0x7fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff], [0x4924924924924924924924924924924924924924924924924924924924924492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249264924924924924924924924924924924924924924924924924924924924922492492492492492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249249249249249324924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249249249249249249, 0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381f81c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e00e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070380381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0fc0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c01c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fffe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe0000003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe0000003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003ffff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff, 0x7ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001fffffffffffff80000000000001ffffffc0000000000000ffffffe00000000000000000000ffffffe00000000000007ffffff00000000000003ffffff800000000000000000003ffffff80000000000001ffffffc0000000000000fffffffffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc00000000000000000001ffffffc0000000000000ffffffe00000000000007ffffff, 0x7fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff], [0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249, 0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07, 0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff0000001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff, 0x7ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff000000000000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff, 0x7fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]]
  np := [0x36db6db6db2db6db6db69b6cb6db2cdae86dba18cdb6db69b6e8633698cb66db2db6cb36ba1b6e86332cdae836db6dae8b68b9b6e8633a2da2e630bb6cdb6db69b6e8633698cb66dba18ce8b68b98c2edb3698cb6630bb6cb6db6d9b6cb6db2cdae86dba18ccb36ba0db6db6ba2da2e6dba18ce8b68b98c2edb32cdae836db6dae8b68b8db6db6db6db6db6db6d8e8b68badb6db60bad9a66dba18ce8b68b98c2edb3a2da2eb6db6d82eb66998c2edb0bad9a6db69b6cdb6db69b6e8633698cb66dba18ce8b68b98c2edb3698cb6630bb6cb6db6d9b6e8633a2da2e630bb6ce8b68badb6db60bad9a6630bb6c2eb669b6da6db3698cb6630bb6cb6db6d98c2edb0bad9a6db69b6cb6db6db6da6db6db6db6, 0xfc7e3f1f8bc7e3f1f8f87e2f1f8bd8ea61fa98d83f1f8f87ea6360f8d8f81f8bc7e2f63a987ea6360bd8ea663f1f8ea6e3b287ea63629b8eca3632bf03f1f8f87ea6360f8d8f81fa98d8a6e3b28d8cafc0f8d8f83632bf0f8fc7e07e2f1f8bd8ea61fa98d82f63a998fc7e3a9b8eca1fa98d8a6e3b28d8cafc0bd8ea663f1f8ea6e3b298fc7e3f1f8fc7e3f1f8ca6e3b2b8fc7e332b8de81fa98d8a6e3b28d8cafc29b8ecae3f1f8ccae37a0d8cafc32b8de8fc7a3f03f1f8f87ea6360f8d8f81fa98d8a6e3b28d8cafc0f8d8f83632bf0f8fc7e07ea63629b8eca3632bf0a6e3b2b8fc7e332b8de83632bf0cae37a3f1e8fc0f8d8f83632bf0f8fc7e0d8cafc32b8de8fc7a3f0f8fc7e3f1e8fc7e3f1f8, 0x3ffff007bffe00ffff801efff86a89fe08f97e800ffff823e5fa02fdfa0007bffe1aa27f823e5fa06a89fe7f803febb80ee823e5fa2ee03ba2fd3e2000ffff823e5fa02fdfa008f97e8bb80ee8bf4f8802fdfa02fd3e20ffff80001efff86a89fe08f97e81aa27f9fe00ffaee03ba08f97e8bb80ee8bf4f8806a89fe7f803febb80ee9fe00ffffc01ffff803fcbb80eebfe00ff3fc8ab008f97e8bb80ee8bf4f882ee03baff803fcff22ac0bf4f883fc8ab0fffbc0000ffff823e5fa02fdfa008f97e8bb80ee8bf4f8802fdfa02fd3e20ffff80023e5fa2ee03ba2fd3e20bb80eebfe00ff3fc8ab02fd3e20ff22ac3ffef0002fdfa02fd3e20ffff800bf4f883fc8ab0fffbc00ffff803ffef007fffe00, 0xfffbfffffffff8001a08fbe89e5ffffbe8000882fffe5f7ffbe9a00006823efa2797fffefa069febba200203feffee822bb2ff96034ffa6ea20000882fffe5f7ffbe9a008aecbfe580d3fe9ba8802cbefff7d3fffa088000001a08fbe89e5ffffbe81a7faee880080ffbffba08aecbfe580d3fe9ba88069febba200203feffee9ffffff8000000ffffffcbbffbfe020022eebfcb008aecbfe580d3fe9ba882effeff808008bbaff2c0beffffd3c8bef882c000000882fffe5f7ffbe9a008aecbfe580d3fe9ba8802cbefff7d3fffa08800022bb2ff96034ffa6ea20bbffbfe020022eebfcb02fbffff4f22fbe20b00002cbefff7d3fffa088000beffffd3c8bef882c000fffffffffefff8000000, 0x6822000882fffeffffbe89e5fff97dfffffffbfffefa7fbe9a000068221a7faec22bb2ffbe89e5a200203e580d3ffffefa7fbffbafa6ea20000882c22bb2f82cbefffff97dfe580d3fdf4fffffbe9a0fa6ea21a088000001a08869febb08aecbfefa2796880080f96034fffffbe9feffeebe9ba88069febb7fffffebbffbfe8800808000000808008bfeffeebffffff6ebfcb008aecbebbffbfcbefffff96034f808008b4f22fbfe9ba886ebfcb0882c000000882c22bb2f82cbefffff97dfe580d3fdf4fffffbe9a0fa6ea21a08800022bb2faeffeff2fbffffe580d3e020022d3c8beffa6ea21baff2c220b00002cbeff2fbfffefffffffdf4fffd3c8beffffbfffa08800220b0000000000, 0x6822000882c001a08869febb08aecbe000882c22bb2f82cbefffffbfffefa2797ffe5f7fbe89e5a200203e580d3fffe5f7f96034ff7d3fffffffffbfffefa7fbe9a0ffffbe9feffeebe9ba887fbe9a0fa6ea21a088000001a08869febb08aecbe1a7faedffffffaeffeff08aecbebbffbfcbefffffbe89e5a200203e580d3e8800808000000808008be580d3e020022d3c8befffffbe9feffeebe9ba887fbffbaffffffdbaff2c3e9ba886ebfcb0882c000000882c22bb2f82cbeff08aecbebbffbfcbeffff82cbeff2fbfffefffffffffe5f7f96034ff7d3fffe580d3e020022d3c8beff7d3fff4f22fbfffefffffbe9a0fa6ea21a088003e9ba886ebfcb0882c001a08800220b0000000000, 0x6822000882c001a08869febb08aecbe000882c22bb2f82cbeff00068221a7faec22bb2f869febb7fffffebbffbfc22bb2faeffeff2fbfffe000882c22bb2f82cbeff08aecbebbffbfcbeffff82cbeff2fbfffefffffffffeffffbe89e5fff97dfefa2796880080f96034ffff97dfe580d3fdf4ffffbe89e5a200203e580d3e8800808000000808008be580d3e020022d3c8beffff97dfe580d3fdf4ffff96034f808008b4f22fbfdf4fffd3c8beffffbfffffffffbfffefa7fbe9a0ffffbe9feffeebe9ba887fbe9a0fa6ea21a088003fffefa7fbffbafa6ea21feffeebffffff6ebfcb0fa6ea21baff2c220b0007fbe9a0fa6ea21a088003e9ba886ebfcb0882c001a08800220b0000000000]
  full := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

noncomputable def tree7 : RT :=
  .ask 0 1 (.ask 0 2 (.ask 0 3 (.leaf 1) (.ask 0 4 (.leaf 1) (.ask 0 5 (.leaf 1) (.ask 0 6 (.leaf 1) (.ask 6 5 (.ask 6 4 (.ask 6 3 (.leaf 7) (.leaf 0)) (.ask 6 3 (.leaf 0) (.leaf 1))) (.ask 4 3 (.leaf 0) (.leaf 1))))))) (.ask 0 3 (.ask 0 4 (.leaf 1) (.ask 0 5 (.leaf 1) (.ask 0 6 (.leaf 1) (.ask 6 5 (.ask 6 4 (.ask 6 2 (.leaf 7) (.leaf 0)) (.ask 6 2 (.leaf 0) (.leaf 1))) (.ask 4 2 (.leaf 0) (.leaf 1)))))) (.ask 0 4 (.ask 0 5 (.leaf 1) (.ask 0 6 (.leaf 1) (.ask 6 5 (.ask 6 3 (.ask 6 2 (.leaf 7) (.leaf 0)) (.ask 6 2 (.leaf 0) (.leaf 1))) (.ask 3 2 (.leaf 0) (.leaf 1))))) (.ask 0 5 (.ask 0 6 (.leaf 1) (.ask 6 4 (.ask 6 3 (.ask 6 2 (.leaf 7) (.leaf 0)) (.ask 6 2 (.leaf 0) (.leaf 1))) (.ask 3 2 (.leaf 0) (.leaf 1)))) (.ask 0 6 (.ask 5 4 (.ask 5 3 (.ask 5 2 (.leaf 6) (.leaf 0)) (.ask 5 2 (.leaf 0) (.leaf 1))) (.ask 3 2 (.leaf 0) (.leaf 1))) (.ask 6 5 (.ask 6 4 (.leaf 7) (.ask 6 3 (.leaf 7) (.leaf 3))) (.ask 4 3 (.leaf 5) (.leaf 3)))))))) (.ask 2 3 (.ask 2 4 (.ask 2 5 (.leaf 3) (.ask 2 6 (.leaf 3) (.ask 2 0 (.leaf 3) (.ask 2 1 (.leaf 3) (.ask 6 5 (.leaf 0) (.leaf 3)))))) (.ask 2 5 (.ask 2 6 (.leaf 3) (.ask 2 0 (.leaf 3) (.ask 2 1 (.leaf 3) (.ask 6 4 (.leaf 0) (.leaf 3))))) (.ask 2 6 (.ask 2 0 (.leaf 3) (.ask 2 1 (.leaf 3) (.ask 5 4 (.leaf 0) (.leaf 3)))) (.ask 2 0 (.ask 6 5 (.ask 6 4 (.ask 6 1 (.leaf 7) (.leaf 0)) (.ask 6 1 (.leaf 0) (.leaf 3))) (.ask 4 1 (.leaf 0) (.leaf 3))) (.ask 6 5 (.ask 4 0 (.ask 6 4 (.leaf 7) (.leaf 2)) (.ask 2 1 (.leaf 0) (.leaf 7))) (.ask 2 1 (.ask 4 0 (.leaf 0) (.leaf 3)) (.leaf 5))))))) (.ask 4 2 (.ask 4 5 (.ask 4 6 (.leaf 5) (.ask 4 0 (.leaf 5) (.ask 4 1 (.leaf 5) (.ask 6 3 (.leaf 0) (.leaf 5))))) (.ask 4 6 (.ask 4 0 (.leaf 5) (.ask 4 1 (.leaf 5) (.ask 5 3 (.leaf 0) (.leaf 5)))) (.ask 4 0 (.ask 6 5 (.ask 6 3 (.ask 6 1 (.leaf 7) (.leaf 0)) (.ask 6 1 (.leaf 0) (.leaf 5))) (.ask 3 1 (.leaf 0) (.leaf 5))) (.ask 6 5 (.ask 3 0 (.ask 6 3 (.leaf 7) (.leaf 2)) (.ask 4 1 (.leaf 0) (.leaf 7))) (.ask 4 1 (.ask 3 0 (.leaf 0) (.leaf 5)) (.leaf 4)))))) (.ask 5 0 (.ask 5 6 (.ask 5 4 (.leaf 6) (.ask 5 3 (.leaf 6) (.ask 5 2 (.leaf 6) (.ask 1 4 (.leaf 0) (.leaf 6))))) (.ask 5 4 (.ask 5 3 (.leaf 6) (.ask 6 1 (.leaf 0) (.leaf 6))) (.ask 6 1 (.ask 6 4 (.ask 6 3 (.leaf 7) (.leaf 0)) (.ask 4 3 (.leaf 3) (.leaf 0))) (.ask 5 2 (.ask 4 3 (.leaf 0) (.leaf 6)) (.leaf 4))))) (.ask 5 1 (.ask 5 2 (.ask 6 0 (.ask 6 4 (.ask 6 3 (.leaf 7) (.leaf 0)) (.ask 6 3 (.leaf 0) (.leaf 6))) (.ask 5 6 (.leaf 6) (.ask 4 3 (.leaf 0) (.leaf 6)))) (.ask 0 4 (.ask 5 3 (.ask 0 6 (.leaf 0) (.leaf 6)) (.ask 5 6 (.leaf 0) (.leaf 1))) (.ask 3 4 (.ask 5 3 (.leaf 6) (.leaf 7)) (.ask 6 0 (.leaf 0) (.leaf 6))))) (.ask 6 4 (.leaf 7) (.ask 6 3 (.leaf 7) (.ask 6 2 (.ask 3 4 (.leaf 0) (.leaf 7)) (.leaf 4))))))))

noncomputable def cert7_0 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨9, [], 0xca86420000200c8a6420000200c6a8420000200c4a8620000200c2a8640000200c0a8642000200a8c6420000200a6c8420000200a4c8620000200a2c8640000200a0c864200020086ca42000020084ca62000020082ca64000020080ca64200020064ca82000020062ca84000020060ca84200020042ca86000020040ca86200020020ca8640002⟩)
      (.leaf ⟨1, [272, 306, 32, 66, 82, 84, 101], 0xca86420020000ca86420020100ca86420020100ca86420020100ca86420020100ca86420020100ca86420020000ca86420020000ca86420020000ca86420020100ca86420020100ca86420020000ca86420020000ca86420020100ca86420020100ca86420020100ca86420020000ca86420020000ca86420020000ca86420020000ca864200201⟩))
     (.leaf ⟨2, [272, 32, 67, 83, 100, 101], 0xca86420010000ca86420010000a84c62000d500ca864200102006a8c420010a006a8c420010a00c64a82000d500ca86420010000ac684200102008c6a420010a008c6a420010a00ca864200100008c6a420010200ac68420010a00ac68420010a006a8c420010200ca86420010a00ca86420010a00ca86420010000ca86420010000ca864200101⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 84, 100], 0x86420ca014900ca86420008000ca8642000ec00c4a862000b400a8c6420009200a8c6420009200ca86420008000ac8642000ec00a4c862000b400c8a6420009200c8a6420009200ca86420008c00ca4862000b600ca86420008000ca86420008000ca48620011c00ca86420008000ca86420008000ca8642000c200ca8642000c200ca864200081⟩)
     (.leaf ⟨2, [272, 306, 340, 32, 100], 0xca86420018000ca86420018000ca86420021e00ca86420021e00ca82064021e00ca82064021e00ca86420018100ca86420022000ca86420022000ca82064022000ca82064022000ca86420022000ca86420022000ca82064022000ca82064022000ca86420018100ca86420018000ca86420018000ca86420018000ca86420018000ca864200181⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 80, 96, 101], 0xca864200040008ca6420004a006ca8420004a004ca8620004a00ca86420004000ca864200040008ac6420004a006ac8420004a004ac8620004a00ca86420004000ca8642000400086ca42000880084ca620008800ca86420007400ca8642000740064ca820008800ca68420007400ca68420007400ca48620007400ca48620007400ca864200041⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 50, 100, 101], 0xca86420014000ca86420014000ca6842001c000ca4862001c00064a8c20022b0064a8c20022b0064c20a8020d00ac6842001c400ac4862001c400ca8642001e000ca8642001e000ca8642001d000ca8462001d000ca86420014000ca86420014000ca86420014000ca86420014000ca86420014000ca86420014000ca86420014000ca864200141⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 64, 100, 101], 0xca8642000c000ca8642000c000ca86420012c00ca84620012c00ac86420014400ac8642001440064c20a8017d00ca86420013000ca84620013000ca86420014200ca86420014200ca86420013400ca84620013400ca8642000c000ca8642000c000ca86420014000ca8642000c000ca8642000c000ca8642000c000ca8642000c000ca8642000c1⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 66, 99, 100, 101], 0xca8642001c000ca8642001c000ca8642001c000ca8642001c100ca8642001c100ca8642001c100ca8642001c100ca8642001c100ca8642001c100ca8642001c100ca8642001c100ca8642001c100ca8642001c000ca8642001c000ca8642001c000ca8642001c100ca8642001c000ca8642001c000ca8642001c000ca8642001c000ca8642001c1⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [16, 50, 100, 101], 0xca86420002000ca86420002000c6a8420003c00c4a8620003c00c2a8064003c00c0a8264003c006420ca8005d00ac68420003e00ac48620003e00ac28064003e00ac08264003e008c6a420003e008c4a620003e008c2a064003e008c0a264003e00ca8642000200062c40a800380060c42a800380042c60a800380040c62a8003800ca864200020⟩)
      (.leaf ⟨1, [272, 306, 340, 32, 66, 100], 0xca86420022000ca86420022000ca86420022100ca86420022100ca86420022100ca86420022100ca86420022100ca86420022000ca86420022000ca86420022100ca86420022100ca86420022000ca86420022000ca86420022100ca86420022100ca86420022100ca86420022000ca86420022000ca86420022000ca86420022000ca864200221⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 99, 100, 101], 0xca86420012000ca86420012000ca864200120006a8c420020500a8c642001d200a8c642001d20064c20a801ed008c4a620021500ca8642001ac00c86a42001c000c86a42001c000ac48620021500c8a642001ac00ca6842001c000ca6842001c000ca86420012000ca86420012000ca86420012000ca86420012000ca86420012000ca864200121⟩))
    (.node
     (.leaf ⟨3, [272, 32, 82, 98, 83, 100], 0x486ca20014d00ca8642000a000c6a8420010400ca8642000a000a684c20012800a684c20012800a8c6420010400ca8642000a000ca8642000a000c864a20012800c864a200128004ca8620014b006ac8420016b00ac64820011600ac648200116008ca6420016b00ca84620011600ca84620011600ca8642000a000ca8642000a000ca8642000a1⟩)
     (.leaf ⟨1, [272, 32, 48, 84, 100, 101], 0xca8642001a000ca8642001a000ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a000ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a100ca8642001a000ca8642001a000ca8642001a000ca8642001a000ca8642001a1⟩)))
   (.node
    (.node
     (.leaf ⟨3, [97, 98, 67, 83, 100, 101], 0xca86420006000ca86420006000a8420c6009500ca86420006000ca864200060006a842c001430042c60a8008100ca8642000600082c60a400ed0084c60a200ed00ca8642000e200ca86420006000a2c608400ed00a4c608200ed00c8a642000e2002ca806400f7004ca806200f700c42a860010d006a8c042007d006a82c400109006a84c200109⟩)
     (.leaf ⟨2, [272, 306, 64, 96, 82, 98], 0xac8642001f6008ca206401f600ca86420016000ca86420016000ca86420016000ca86420016000a8c642001f800ca86420016000ca86420016000ca8206401e800ca8206401e800c8a642001e800c8a642001e800ca86420016000ca86420016000ca86420016100ca86420021800ca86420021800ca86420021800ca86420021800ca864200161⟩))
    (.node
     (.leaf ⟨3, [272, 289, 64, 80, 96], 0x86ca420018700a6c8420018700a8c6420018900ca8642000e000ca8642000e000ca8642000e000c6a8420018700c8a6420018900ca8642000e000ca8642000e000ca8642000e000ca86420018900ca8642000e000ca8642000e000ca8642000e000ca86420018200ca86420018200ca86420018200ca8642000e100ca8642000e100ca8642000e1⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 50, 100, 101], 0xca8642001e000ca8642001e000ca8642001e100ca8642001e100ca8642001e100ca8642001e100ca8642001e100ca8642001e100ca8642001e100ca8642001e000ca8642001e000ca8642001e100ca8642001e100ca8642001e000ca8642001e000ca8642001e000ca8642001e000ca8642001e000ca8642001e000ca8642001e000ca8642001e1⟩))))

noncomputable def cert7_1 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [272, 96], 0xac864200022008ca64200022006ca84200022004ca8620002200ca86420001000ca86420001000a8c6420002600a6c8420002600a4c8620002600ca86420002400ca8642000240086ca42000260084ca620002600c8a6420002400c8a642000240064ca820002600c6a8420002400c6a8420002400c4a8620002400c4a8620002400ca864200011⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 66, 100, 101], 0xca86420021000ca86420021000ca86420021100ca86420021100ca86420021100ca86420021100ca86420021100ca86420021100ca86420021100ca86420021100ca86420021100ca86420021000ca86420021000ca86420021000ca86420021000ca86420021100ca86420021000ca86420021000ca86420021000ca86420021000ca864200211⟩))
     (.leaf ⟨2, [272, 32, 48, 98, 67, 99, 101], 0xca8642001100064ac82001e900ca86420011000ca86420011000a8c642001ca00a8c642001ca00ca8642001a200c48a62001770086c20a4017b00c86a42001b800c86a42001b800ca86420011000c8a642001a600ca6482001c000ca6482001c000ac86420016b00ca86420011000ca86420011000ca86420011000ca86420011000ca864200111⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 80, 100, 101], 0xca86420009000ca86420009000ca8642000f200c4a8620012c00ca8642000fe00ca8642000fe00c64a820017300ca8642000f400c4a8620012e00ca86420009000ca86420009000c8a642000f400c48a620012e00ca86420009000ca86420009000c4a8620013a00ca86420009000ca86420009000ca86420014200ca86420014200ca864200091⟩)
     (.leaf ⟨1, [16, 97, 50, 98, 99, 84, 100, 101], 0xca86420019000ca86420019000ca86420019000ca86420019000ca86420019000ca86420019100ca86420019000ca86420019100ca86420019100ca86420019100ca86420019100ca86420019100ca86420019100ca86420019100ca86420019100ca86420019000ca86420019100ca86420019100ca86420019100ca86420019100ca864200190⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 48, 99, 100, 101], 0xca86420005000ca86420005000ca86420005000ca84620009800a8c6420008c00a8c6420008c00c64a82000cf008c4a62000db00ca84620009a00c8a6420008200c8a6420008200ac4862000db00c8a4620009a00ca86420008200ca86420008200ca8462000a600ca86420005000ca86420005000ca8642000ae00ca8642000ae00ca864200051⟩)
     (.leaf ⟨2, [272, 306, 80, 66, 98, 101], 0xca86420015000c8a642001ec00ca86420015000ca86420015000ac8206401f600ac8206401f600ac86420014a00c820a64018900c820a64018900ca86420015000ca86420015000ca86420015000ca86420015000ca8642001f800ca8642001f800ca86420015100ca86420017600ca86420017600ca86420017600ca86420017600ca864200151⟩))
    (.node
     (.leaf ⟨3, [272, 306, 80, 82, 101], 0xca8642000d000c8a6420015a00ca86420014e00ca86420014e00ca82064014e00ca82064014e00c8a6420015c00ca8642000d000ca8642000d000ca8642000d000ca8642000d000ca86420015200ca86420015200ca82064015200ca82064015200ca8642000d100ca86420017400ca86420017400ca86420017400ca86420017400ca8642000d1⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 50, 67, 100, 101], 0xca8642001d000ca8642001d000ca8642001d100ca8642001d000ca8642001d100ca8642001d100ca8642001d100ca8642001d100ca8642001d100ca8642001d100ca8642001d100ca8642001d000ca8642001d100ca8642001d000ca8642001d000ca8642001d000ca8642001d000ca8642001d000ca8642001d000ca8642001d000ca8642001d1⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [65, 98, 99, 84, 101], 0xca86420003000a6420c8009500ca86420003000ca86420003000ca2864000600082a64c000c100ca8642000300042c80a600850062c80a400850064c80a2008100ac80642006a004ca20860093006ca2084009300ca86420003000c64a28000af008a2c064007900ca68240006200ca68402006e00ca48260006200ca48602006e00ca82640006c⟩)
      (.leaf ⟨1, [272, 289, 323, 80, 96, 83, 101], 0xca86420023000ca86420023100ca86420023100ca86420023000ca86420023000ca86420023000ca86420023000ca86420023000ca86420023000ca86420023000ca86420023000ca86420023100ca86420023100ca86420023100ca86420023100ca86420023100ca86420023100ca86420023100ca86420023100ca86420023100ca864200231⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 83, 100, 101], 0xca86420013000ca864200130008a4c620021900ca8462001bc00ac6842001d800ac6842001d8006c4a820021900ca86420013000ac6482001bc00ca8642001d800ca8642001d800ca8642001b400ca8642001c400ca86420013000ca86420013000ac6842001c400ca86420013000ca86420013000ca86420013000ca86420013000ca864200131⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 83, 100, 101], 0xca8642000b000ca8642000b000a84c620017d00ca84620011400a8c6420012e00a8c6420012e006c4a820016100ca8642000b000ac86420010e00c8a6420013400c8a6420013400ca86420010a00ca86420011a00ca86420013000ca86420013000ca86420012200ca8642000b000ca8642000b000ca8642000b000ca8642000b000ca8642000b1⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 83, 99, 84, 100], 0xca8642001b100ca8642001b000ca8642001b000ca8642001b100ca8642001b100ca8642001b100ca8642001b000ca8642001b000ca8642001b100ca8642001b100ca8642001b100ca8642001b100ca8642001b100ca8642001b000ca8642001b000ca8642001b100ca8642001b000ca8642001b000ca8642001b000ca8642001b000ca8642001b1⟩)))
   (.node
    (.node
     (.leaf ⟨3, [32, 33, 67, 83, 100, 101], 0xca86420007000ca86420007000420a8c6005f00c4a862000e40060a84c2013b0062a84c0013b00420c6a8005f00ca86420007000a4c682000e40080c64a2013b0082c64a0013b00ca8642000700084c6a2000e400a0c6482013b00a2c6480013b0064a8c2000e400c0a8462013b00c2a8460013b00ca86420007000ca86420007000420ca8600ea⟩)
     (.leaf ⟨2, [272, 306, 32, 96, 82, 98], 0xac864200206008ca6420020800ca86420017000ca86420017000ca86420017000ca864200170008ac6420021400ca86420017000ca86420017000c864a20023300c864a20023300ca86420020400ca86420020400ca86420021800ca86420021800ca86420017100ca86420017000ca86420017000ca86420017000ca86420017000ca864200171⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 67, 83, 100, 101], 0xca8642000f000ca8642000f0008a4c620017100ca4862001ac00ac68420019600ac684200196006c4a820017100ca8642000f000ac4682001ac00ca86420019600ca86420019600ca8642000f000ca4862001ae00ca8642000f000ca8642000f000ac4682001ae00ca8642000f000ca8642000f000ca8642001b400ca8642001b400ca8642000f1⟩)
     (.leaf ⟨1, [272, 306, 64, 66, 82, 100, 101], 0xca8642001f000ca8642001f000ca8642001f100ca8642001f100ca8642001f100ca8642001f100ca8642001f100ca8642001f000ca8642001f000ca8642001f100ca8642001f100ca8642001f000ca8642001f000ca8642001f000ca8642001f000ca8642001f100ca8642001f100ca8642001f100ca8642001f100ca8642001f100ca8642001f1⟩))))

noncomputable def cert7_2 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [99, 100, 101], 0xca86420000800ca86420000800ca86420000800ca86420001400ca86240001400ca860420014006c420a80023008c420a6002300ca86420001600ca86240001600ca86042001600ac42086002300c8a6420001600c8a6240001600c8a6042001600c6a8420001600c6a8240001600c6a8042001600ca86420001c00ca86402001c00ca86204001c⟩)
      (.leaf ⟨1, [272, 306, 32, 80, 66, 82, 101], 0xca86420020800ca86420020900ca86420020900ca86420020900ca86420020900ca86420020900ca86420020900ca86420020800ca86420020800ca86420020800ca86420020800ca86420020800ca86420020800ca86420020900ca86420020900ca86420020900ca86420020800ca86420020800ca86420020800ca86420020800ca864200209⟩))
     (.leaf ⟨2, [272, 32, 50, 66, 82, 100, 101], 0xca86420010800ca86420010800ca86420019e00a86c420016f00a864c2001a800a864c2001a80064ca8200153008c4a62001f100ca864200108008c64a2001ae008c64a2001ae00ac4862001f100ca86420010800ac6482001ae00ac6482001ae00ca86420010800ca8462001aa00ca8462001aa00ca86420010800ca86420010800ca864200109⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 67, 101], 0xca86420008800ca86420008a00ca68420008a00ca48620011e00ac8642000f800ac8642000f800ac86420008a00ac68420008a00ac48620011e00ca8642000f800ca8642000f800ca86420008800ca4862000bc00ca86420008800ca86420008800ca4682000bc00ca86420008800ca86420008800ca86420013200ca86420013200ca864200089⟩)
     (.leaf ⟨2, [272, 289, 323, 48, 80, 96], 0xca86420023900a420c86023b00a420c86023b00ca86420018800ca86420018800ca86420018800c420a86023b00c420a86023b00ca86420018800ca86420018800ca86420018800ca86420018900ca86420018800ca86420018800ca86420018800ca86420018800ca86420018800ca86420018800ca86420018900ca86420018900ca864200189⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 64, 80, 100, 101], 0xca86420004800ca86420004800c6a8420008200c4a8620008200ca86420007600ca86420007600c64a82000d900c84a62000df00c86a42000df00ca86420004800ca86420004800ca4862000df00ca6842000df00ca86420004800ca86420004800c64a82000b800ca86420009000ca86420009000ca84620009000ca84620009000ca864200049⟩)
     (.leaf ⟨2, [272, 306, 96, 82, 98], 0xac86420014e008ca6420015200ca86420014800ca86420014800ca86420014800ca864200148008ac6420015e00ca86420014800ca86420014800ca8642001e600ca8642001e600ca86420014c00ca86420014c00ca86420016000ca86420016000ca86420014900ca86420017000ca86420017000ca86420017000ca86420017000ca864200149⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 64, 80, 96], 0x86420ca016f00a6420c8016f00a8420c6016f00a8620c4016f00ca8642000c800ca8642000c800c6420a8016f00c8420a6016f00c8620a4016f00ca8642000c800ca8642000c800ca42086016f00ca62084016f00ca8642000c800ca8642000c800ca82064016f00ca8642000c800ca8642000c800ca8642000c800ca8642000c800ca8642000c9⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 66, 67, 84, 100], 0xca8642001c900ca8642001c800ca8642001c900ca8642001c900ca8642001c900ca8642001c900ca8642001c800ca8642001c900ca8642001c900ca8642001c900ca8642001c900ca8642001c800ca8642001c800ca8642001c800ca8642001c800ca8642001c900ca8642001c800ca8642001c800ca8642001c800ca8642001c800ca8642001c9⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [98, 67, 83, 100, 101], 0xca86420002800ca86420002800a8420c6004d00ca86420002800ca86420006000ca864020060004c620a8004700ca864200028008c620a4004900ca86420006400ca86402006400ca86420002800ac62084004900c8a6420006400c8a6402006400ca82064007700c4a8062008300c4a8260008300ca86420006600ca86402006600ca864200072⟩)
      (.leaf ⟨1, [272, 289, 48, 64, 80, 84, 101], 0xca86420022800ca86420022900ca86420022900ca86420022900ca86420022900ca86420022900ca86420022800ca86420022900ca86420022800ca86420022800ca86420022800ca86420022900ca86420022800ca86420022800ca86420022800ca86420022800ca86420022800ca86420022800ca86420022900ca86420022900ca864200229⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 66, 99, 101], 0xca86420012800c8a642001ac00ca864200128006a8c420020500a8c462001d400a8c462001d4006c420a801fb0084ca620020900ac8462001ae00c864a2001ba00c864a2001ba00ac48620021500ca86420012800ca6482001d000ca6482001d000ca86420012800ca86420012800ca86420012800ca86420012800ca86420012800ca864200129⟩))
    (.node
     (.leaf ⟨3, [272, 32, 50, 66, 101], 0xca8642000a80064ac82001530084ac620015300ca8642000aa0086a4c20011c0086a4c20011c0064ca82001530084ca620015300ac8642000aa0086c4a20011c0086c4a20011c00ca48620015900ca8642000a800ca6482000bc00ca6482000bc00ca8642000a800ca8462000bc00ca8462000bc00ca8642000a800ca8642000a800ca8642000a9⟩)
     (.leaf ⟨1, [272, 32, 48, 82, 98, 67, 83, 99], 0xca8642001a900ca8642001a900ca8642001a800ca8642001a800ca8642001a900ca8642001a900ca8642001a900ca8642001a800ca8642001a800ca8642001a900ca8642001a900ca8642001a800ca8642001a900ca8642001a900ca8642001a900ca8642001a900ca8642001a800ca8642001a800ca8642001a800ca8642001a800ca8642001a9⟩)))
   (.node
    (.node
     (.leaf ⟨3, [80, 97, 98, 99, 100, 101], 0xca86420006800ca86420006800ca86420006800ca86420006800ca86420006800a8642c000c900642c0a800b700842c0a600b700862c0a400b700864c0a200b700ca86420006800c86a42000e600c84a62000e600c82a64000e600642ca80012700c64a82000e600c62a84000e600842ca60012700c42a86000e600862ca40012700864ca200127⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 84, 100], 0x8ca6420021f00ca86420016800a8c6420020000a8c6420020000a8c6420017a00a8c6420017a00ca86420016800c8a6420020000c8a6420020000c8a6420017a00c8a6420017a00ca86420016800ca86420016800ca86420021200ca86420021200ca86420016900ca86420016800ca86420016800ca86420016800ca86420016800ca864200169⟩))
    (.node
     (.leaf ⟨2, [16, 97, 50, 66, 83, 100, 101], 0xca8642000e800ca8642000e8000284ac601470002a68c4014700ca8642000e80064a82c001310020c64a8014100ca8642000e80020c86a401350084c60a201310084c62a001c50020ca486013500ca8642000e800a6c4082013100a6c428001c500ca8642000e8008c4a06201d900c8a246001bd00ac6804201d900ca8264001bd00ca8642000e8⟩)
     (.leaf ⟨1, [272, 306, 80, 96, 66, 82, 98], 0xca8642001e900ca8642001e900ca8642001e800ca8642001e800ca8642001e800ca8642001e800ca8642001e900ca8642001e800ca8642001e800ca8642001e800ca8642001e800ca8642001e800ca8642001e800ca8642001e900ca8642001e900ca8642001e900ca8642001e900ca8642001e900ca8642001e900ca8642001e900ca8642001e9⟩))))

noncomputable def cert7_3 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [66, 83, 100, 101], 0xca86420001800ca8642000180048a20c60047006a820c4004700ca82640003200ca80642003200c6420a8004d00ca86420001800ac48620002800ac86240003000ac860420030008c6a420002800ca864200018008ca42600030008ca4062003000ca82064004900ca86420003400ca86402003400c8a4620003400c8a4602003400ca86420003e⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 96, 82, 98], 0xca86420021900ca86420021900ca86420021800ca86420021800ca86420021800ca86420021800ca86420021900ca86420021800ca86420021800ca86420021900ca86420021900ca86420021900ca86420021900ca86420021800ca86420021800ca86420021900ca86420021800ca86420021800ca86420021800ca86420021800ca864200219⟩))
     (.leaf ⟨2, [272, 32, 48, 82, 67, 99, 101], 0xca86420011800a46c82001f900ca8642001180086ac420020900a8c642001ba00a8c642001ba00ac8642001a4004c8a620020500ca86420011800c86a42001ce00c86a42001ce00ca86420011800ca68420021700ca6482001c400ca6482001c400ca8642001ae00ca86420011800ca86420011800ca86420011800ca86420011800ca864200119⟩))
    (.node
     (.leaf ⟨3, [272, 32, 98, 99, 100, 101], 0xca86420009800ca86420009800ca86420009800ca86420009800a86c420012600a86c4200126006c4a8200157008c4a62001570086ca420016900c86a420010c00c86a420010c00ac48620015700a6c8420016900ca68420010c00ca68420010c00a8c6420016900ca86420010c00ca86420010c00ca86420009800ca86420009800ca864200099⟩)
     (.leaf ⟨1, [272, 48, 64, 80, 96, 99, 100, 101], 0xca86420019800ca86420019800ca86420019800ca86420019900ca86420019800ca86420019800ca86420019900ca86420019900ca86420019900ca86420019800ca86420019800ca86420019900ca86420019900ca86420019800ca86420019800ca86420019900ca86420019800ca86420019800ca86420019900ca86420019900ca864200199⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 48, 64, 80, 101], 0xca86420005800ca86420009000ca68420009000c4a862000c000a864c2000e100a864c2000e100ca86420009200ca68420009200c4a862000c200ca86420005800ca86420005800ca4208600db00c4a862000c400ca86420005800ca86420005800c4a682000c400ca86420005800ca86420005800ca8642000c600ca8642000c600ca864200059⟩)
     (.leaf ⟨2, [272, 306, 64, 66, 101], 0xca86420015800ca86420015a00ac86420015e00ac86420015e00ac82064015e00ac82064015e00ac86420015a00ca86420015e00ca86420015e00ca82064015e00ca82064015e00ca86420015800ca86420015800ca86420015800ca86420015800ca86420015900ca86420017e00ca86420017e00ca86420017e00ca86420017e00ca864200159⟩))
    (.node
     (.leaf ⟨3, [272, 306, 32, 98], 0xac8642000da008ca642000da00ca8642000d800ca8642000d800ca8642000dc00ca8642000dc00a8c6420016400ca86420016200ca86420016200ca86420017200ca86420017200c8a6420016200c8a6420016200c8a6420017200c8a6420017200ca8642000d900ca8642000d800ca8642000d800ca8642000d800ca8642000d800ca8642000d9⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 83, 100, 101], 0xca8642001d800ca8642001d800ca8642001d900ca8642001d900ca8642001d900ca8642001d900ca8642001d900ca8642001d800ca8642001d900ca8642001d800ca8642001d800ca8642001d900ca8642001d900ca8642001d800ca8642001d800ca8642001d900ca8642001d800ca8642001d800ca8642001d800ca8642001d800ca8642001d9⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [64, 65, 82, 99, 101], 0xca86420003800c8a6204006a00ca86420003800820a6c4005f00c2a8640006e00c0a8642006e00a8c4206006a00820c4a6005f00ca86420003800a2c8460006e00a0c8462006e0086ca204006c0084ac206006c00ca86420003800ca86420003800ca64820007000a40c86200bb00a42c86000bb00c60a84200bb00c62a84000bb00ca648200097⟩)
      (.leaf ⟨1, [272, 289, 323, 357, 48, 80], 0xca86420023900ca86420023900ca86420023900ca86420023800ca86420023800ca86420023800ca86420023900ca86420023900ca86420023800ca86420023800ca86420023800ca86420023900ca86420023800ca86420023800ca86420023800ca86420023800ca86420023800ca86420023800ca86420023900ca86420023900ca864200239⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 67, 83, 100], 0xca8642001b400ca864200138008a4c620021900ca8642001ba00a68c42001dc00a68c42001dc006c4a820021900ca86420013800ac6842001ba00c86a42001dc00c86a42001dc00ca86420013800ca8642001ca00ca86420013800ca86420013800ac6842001ca00ca86420013800ca86420013800ca86420013800ca86420013800ca864200139⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 98, 99, 84], 0xca86420010e00c8a6420010e00ca8642000b800ca8642000b800a8c6420013e00a8c6420013e00ca8642000b800ac86420011600ac84620011600c864a20013a00c864a20013a008ca64200116008ca4620011600ca64820013a00ca64820013a00a8c6420016500ca8642000b800ca8642000b800ca8642000b800ca8642000b800ca8642000b9⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 98, 99, 84, 100], 0xca8642001b900ca8642001b800ca8642001b800ca8642001b800ca8642001b900ca8642001b900ca8642001b800ca8642001b900ca8642001b900ca8642001b900ca8642001b900ca8642001b900ca8642001b900ca8642001b800ca8642001b800ca8642001b900ca8642001b800ca8642001b800ca8642001b800ca8642001b800ca8642001b9⟩)))
   (.node
    (.node
     (.leaf ⟨3, [272, 48, 83, 100, 101], 0xca86420007800ca86420007800a84c620016300ca84620009e00a8c642000ec00a8c642000ec006c4a820014900ca86420007800ac48620009a00c8a6420008a00c8a6420008a00ca86420007c00c8a462000a200ca86420008600ca86420008600c8a6420016700ca86420007800ca86420007800ca8642000b000ca8642000b000ca864200079⟩)
     (.leaf ⟨2, [272, 306, 32, 64, 82, 101], 0xca86420017800ca86420020a00ca86420020c00ca86420020c00ca82064017600ca82064017600ca86420017a00ca86420017800ca86420017800ca82064020800ca82064020800ca86420021400ca86420021400ca86420017800ca86420017800ca86420017900ca86420017800ca86420017800ca86420017800ca86420017800ca864200179⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 67, 101], 0xca8642000f800c8a642000f400c6a842000f400c4a862001400086a4c2002250086a4c20022500ca8642000fa00ca6842000fa00c4a862001cc00ca8642000f800ca8642000f800ca8642000f8004c8a620013c00ca8642000f800ca8642000f8004c6a820013c00ca8642000f800ca8642000f800ca86420014600ca86420014600ca8642000f9⟩)
     (.leaf ⟨1, [272, 306, 64, 80, 66, 98, 101], 0xca8642001f800ca8642001f900ca8642001f800ca8642001f800ca8642001f900ca8642001f900ca8642001f900ca8642001f900ca8642001f900ca8642001f800ca8642001f800ca8642001f800ca8642001f800ca8642001f800ca8642001f800ca8642001f900ca8642001f900ca8642001f900ca8642001f900ca8642001f900ca8642001f9⟩))))

noncomputable def cert7_4 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨7, [100, 101], 0xca86420000400ca86420000400ca86420000800ca84620000800ca82640000800ca80642000800c6420a8001100ca86420000a00ca84620000a00ca82640000a00ca80642000a00c8a6420000a00c8a4620000a00c8a2640000a00c8a0642000a00ca86420000c00ca86240000c00ca86042000c00ca84260000c00ca84062000c00ca82064000c⟩)
      (.leaf ⟨1, [272, 306, 32, 96, 66, 82, 98], 0xca86420020500ca86420020500ca86420020400ca86420020400ca86420020400ca86420020400ca86420020500ca86420020400ca86420020400ca86420020500ca86420020500ca86420020400ca86420020400ca86420020500ca86420020500ca86420020500ca86420020400ca86420020400ca86420020400ca86420020400ca864200205⟩))
     (.leaf ⟨2, [272, 32, 66, 98, 99, 84, 101], 0xca864200104004a6c820014d00ca86420010400ca86420010400a86c42001ae00a86c42001ae00ca864200104004c8a620014b006c8a420016b00c86a42001a600c86a42001a600c8a6420019c00ca86420010400ca6482001ac00ca6482001ac00ac86420016d00ca8462001a200ca8462001a200ca86420010400ca86420010400ca864200105⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 83, 100], 0xca86420008600ca86420008400ca6842000ec00c4a862000ba00a6c842000f800a6c842000f800ac8642000ec00ca86420008400a4c682000ba00c8a642000f800c8a642000f800ca86420008e00c4a8620011c00ca86420008400ca86420008400a4c6820011c00ca86420008400ca86420008400ca8642000c400ca8642000c400ca864200085⟩)
     (.leaf ⟨2, [272, 289, 323, 80, 99], 0xca86420022c00ca86420018400ca86420018400ca86420022e00ca86420022e00ca86420022e00ca86420023b00ca86420023b00ca86420018400ca86420018400ca86420018400ca86420018500ca86420023600ca86420023600ca86420023600ca86420023600ca86420023600ca86420023600ca86420018500ca86420018500ca864200185⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 64, 84, 100], 0x864ca2000cb00ca86420004400c6a8420007a00c4a8620007a00a8c6420004a00a8c6420004a00ca86420004400a6c8420007a00a4c8620007a00c8a6420004a00c8a6420004a00ca68420005400ca48620005400ca86420004400ca8642000440064ca82000a800ca86420008000ca86420008000ca84620008000ca84620008000ca864200045⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 80, 84, 101], 0xca86420014400a6420c8020500ca6842001d800ca4862001d800ac8642001e400ac8642001e400ca86420014400ca8642001da00ca8462001da00ca86420014400ca86420014400ca8642001dc00ca8462001dc00ca86420014400ca86420014400ca82064020100ca86420014400ca86420014400ca86420014400ca86420014400ca864200145⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 64, 83, 100], 0xca86420013000ca8642000c400ca68420012e00ca84620013a00a6c8420014600a6c8420014600ac86420012e00ca8642000c400ac64820013a00c8a6420014600c8a6420014600ca86420013800ca86420013c00ca8642000c400ca8642000c400ac68420013c00ca8642000c400ca8642000c400ca8642000c400ca8642000c400ca8642000c5⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 66, 83, 100, 101], 0xca8642001c400ca8642001c400ca8642001c500ca8642001c500ca8642001c500ca8642001c500ca8642001c500ca8642001c400ca8642001c500ca8642001c500ca8642001c500ca8642001c500ca8642001c400ca8642001c400ca8642001c400ca8642001c500ca8642001c400ca8642001c400ca8642001c400ca8642001c400ca8642001c5⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [272, 80, 96], 0xca864200040008ca64200046006ca84200046004ca8620004600ca86420002400ca864200024008ac64200046006ac84200046004ac8620004600ca86420002400ca8642000240086ca42000560084ca620005600ca86420004c00ca86420004c0064ca820005600ca68420004c00ca68420004c00ca48620004c00ca48620004c00ca864200025⟩)
      (.leaf ⟨1, [272, 289, 64, 80, 96, 101], 0xca86420022400ca86420022500ca86420022500ca86420022400ca86420022400ca86420022400ca86420022500ca86420022500ca86420022400ca86420022400ca86420022400ca86420022500ca86420022400ca86420022400ca86420022400ca86420022500ca86420022500ca86420022500ca86420022500ca86420022500ca864200225⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 67, 99, 101], 0xca8642001240046a20c801f700ca8642001240086ac4200209008a6c42001ca008a6c42001ca00ac8642001aa004c8a620020500ca8642001ae00c86a42001c200c86a42001c200ca86420012400ca68420021100ca6842001c600ca6842001c600ca86420012400ca86420012400ca86420012400ca86420012400ca86420012400ca864200125⟩))
    (.node
     (.leaf ⟨3, [272, 32, 50, 100, 101], 0xca8642000a400ca8642000a400c6a8420009e00ca8642000a600a86c420011c00a86c420011c0064c20a800d300ac6842000a2008c6a420016b00c86a42000ba00c86a42000ba008c6a42000a200ac68420016b00ca6842000ba00ca6842000ba00ca8642000a400ca86420011e00ca86420011e00ca8642000a400ca8642000a400ca8642000a5⟩)
     (.leaf ⟨1, [272, 32, 48, 98, 67, 83, 100, 101], 0xca8642001a400ca8642001a400ca8642001a500ca8642001a400ca8642001a500ca8642001a500ca8642001a500ca8642001a400ca8642001a500ca8642001a500ca8642001a500ca8642001a400ca8642001a500ca8642001a500ca8642001a500ca8642001a500ca8642001a400ca8642001a400ca8642001a400ca8642001a400ca8642001a5⟩)))
   (.node
    (.node
     (.leaf ⟨3, [81, 98, 67, 83, 100, 101], 0xca86420006400ca864200064002a840c6005900ca864200064006a840c2009100ca8640200e2004c620a8005900ca864200064008c620a4009100ca86420006400ac6820400e200ca86420006400a2c60840083004ca608200fb00a24c6800111002ac806400fb00c4a8062008300c42a86001110086ca04200f100a682c40010500c864a200105⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 101], 0xca86420016400ca86420016600ac86420016a00ac86420016a00ac82064017800ac82064017800ac86420016600ca86420016a00ca86420016a00ca82064017800ca82064017800ca86420016400ca86420016400ca86420017e00ca86420017e00ca86420016500ca86420016400ca86420016400ca86420016400ca86420016400ca864200165⟩))
    (.node
     (.leaf ⟨2, [80, 81, 50, 66, 99, 100, 101], 0xca8642000e400ca8642000e400ca8642000e40020a86c400c3004086ac2013b004286ac0013b006c420a80143008c420a6014300c8620a401e500ca8642000e400ca8642000e400a20c48600af00ca8642000e40060ca48201bb0062ca48001bb00ca8642000e40080ca46201bb0082ca46001bb00c0a864201b900c2a864001b900c864a200103⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 96, 100, 101], 0xca8642001e400ca8642001e400ca8642001e500ca8642001e500ca8642001e400ca8642001e400ca8642001e500ca8642001e500ca8642001e500ca8642001e400ca8642001e400ca8642001e500ca8642001e500ca8642001e400ca8642001e400ca8642001e500ca8642001e400ca8642001e400ca8642001e400ca8642001e400ca8642001e5⟩))))

noncomputable def cert7_5 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [98, 99, 100, 101], 0xca86420001400ca86420001400ca86420001400ca86420001400ca86420002a00ca86402002a0064c20a800450084c20a600450086c20a4004500ca86420002c00ca86402002c00a4c2086004500a6c2084004500c8a6420002c00c8a6402002c00a8c2064004500c6a8420002c00c6a8402002c00c4a8620002c00c4a8602002c00ca86420003a⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 66, 82, 101], 0xca86420021400ca86420021500ca86420021500ca86420021500ca86420021500ca86420021500ca86420021500ca86420021400ca86420021400ca86420021500ca86420021500ca86420021400ca86420021400ca86420021400ca86420021400ca86420021500ca86420021400ca86420021400ca86420021400ca86420021400ca864200215⟩))
     (.leaf ⟨2, [272, 32, 48, 82, 99, 100, 101], 0xca86420011400ca86420011400ca864200114006a8c420020500a8c462001c200a8c462001c200c64a82001f9008c4a620021500ca86420011400c8a642001c000c8a642001c000ac48620020b00ca8462001a400ca8642001bc00ca8642001bc00ca8642001ac00ca86420011400ca86420011400ca86420011400ca86420011400ca864200115⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 80, 96], 0xca8642000fc00c8a642000fc00c6a842000fc004ca862000c600ca86420009400ca86420009400a8c642000fc00a6c842000fc004ac862000c600ca86420009400ca8642000940086ca42000fc0048ca62000c600ca86420009400ca8642000940046ca82000c600ca86420009400ca86420009400ca8642000c800ca8642000c800ca864200095⟩)
     (.leaf ⟨1, [272, 48, 64, 80, 83, 84, 100, 101], 0xca86420019400ca86420019400ca86420019400ca86420019500ca86420019500ca86420019500ca86420019400ca86420019400ca86420019500ca86420019400ca86420019400ca86420019500ca86420019500ca86420019400ca86420019400ca86420019500ca86420019400ca86420019400ca86420019500ca86420019500ca864200195⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 48, 67, 83, 99], 0x864ca2000d100a64c82000d100ca86420005400c4a862000aa00a86c420008c00a86c420008c00c64a82000d100ca86420005400a4c862000aa00c86a420008c00c86a420008c00ca8642000540084ca62000aa00ca68420008c00ca68420008c00ca8462000ac00ca86420005400ca86420005400ca8642000b600ca8642000b600ca864200055⟩)
     (.leaf ⟨2, [272, 306, 64, 82, 100, 101], 0xca86420015400ca86420015400ca8642001ec00ca8642001ec00c8a206401ec00c8a206401ec00ca86420021d00ca86420015400ca86420015400c8a206401f000c8a206401f000ca8642001f000ca8642001f000ca86420015400ca86420015400ca86420015500ca86420020a00ca86420020a00ca86420020a00ca86420020a00ca864200155⟩))
    (.node
     (.leaf ⟨3, [272, 306, 64, 82, 98], 0x820ca64018100c8a6420015000ca8642000d400ca8642000d400ca86420016000ca86420016000a8c6420015000ca8642000d400ca8642000d400ac86420016000ac864200160008ca6420014c008ca6420014c00ca8642000d400ca8642000d400ca8642000d500ca86420017c00ca86420017c00ca86420017c00ca86420017c00ca8642000d5⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 50, 66, 83, 100], 0xca8642001d500ca8642001d400ca8642001d400ca8642001d500ca8642001d500ca8642001d500ca8642001d400ca8642001d400ca8642001d500ca8642001d500ca8642001d500ca8642001d500ca8642001d400ca8642001d400ca8642001d400ca8642001d400ca8642001d400ca8642001d400ca8642001d400ca8642001d400ca8642001d5⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [49, 66, 83, 100, 101], 0xca86420003400ca8642000340048a20c600590062a80c4007f00ca26840006600ca86042006e0026c40a8005900ca86420003400ac4862000660084c60a2007f00ac68024006e0086ca420006400ca864200034008c2a6400062008ca6402006c006a4c820006200ca864200034006ac8204006c00ca86042008700a6c284000a300c8a462000a3⟩)
      (.leaf ⟨1, [272, 289, 323, 48, 80, 101], 0xca86420023400ca86420023500ca86420023500ca86420023500ca86420023500ca86420023500ca86420023500ca86420023500ca86420023400ca86420023400ca86420023400ca86420023500ca86420023400ca86420023400ca86420023400ca86420023400ca86420023400ca86420023400ca86420023500ca86420023500ca864200235⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 67, 100, 101], 0xca86420013400ca864200134008a4c620021900ca8462001c000ac8642001dc00ac8642001dc00ca8642001b200ca8642001b400ca8462001c400c8a642001d800c8a642001d800ca86420013400ca8642001c600ca86420013400ca86420013400ca8642001d000ca86420013400ca86420013400ca86420013400ca86420013400ca864200135⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 67, 99, 101], 0xca8642000b4006a4c820016100ca8642000b400ca86420011000a8c6420013800a8c6420013800ac86420010a00c84a620017d00ca86420011800c86a420012e00c86a420012e00ca8642000b400c8a6420011600ca68420013400ca68420013400ca86420012400ca8642000b400ca8642000b400ca8642000b400ca8642000b400ca8642000b5⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 67, 83, 100, 101], 0xca8642001b400ca8642001b400ca8642001b500ca8642001b500ca8642001b500ca8642001b500ca8642001b500ca8642001b400ca8642001b500ca8642001b500ca8642001b500ca8642001b400ca8642001b500ca8642001b400ca8642001b400ca8642001b500ca8642001b400ca8642001b400ca8642001b400ca8642001b400ca8642001b5⟩)))
   (.node
    (.node
     (.leaf ⟨3, [272, 64, 80, 96, 101], 0xca86420007400ca864200076006ca84200092004ca8620009200ca86420007400ca86420007400ac864200076006ac84200092004ac8620009200ca86420007400ca8642000740068ca42000f80048ca62000f800ca86420007400ca8642000740064ca820013200ca8642000fc00ca8642000fc00ca8462000fc00ca8462000fc00ca864200075⟩)
     (.leaf ⟨2, [272, 306, 32, 80, 82, 101], 0xca86420017400c8a6420021000ca86420020600ca86420020600ca82064020600ca82064020600c8a6420021200ca86420017400ca86420017400ca86420017400ca86420017400ca86420020800ca86420020800ca82064020800ca82064020800ca86420017500ca86420017400ca86420017400ca86420017400ca86420017400ca864200175⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 83, 100, 101], 0xca8642000f400ca8642000f400ca68420019200c4a862001c000a684c20022500a684c20022500ca86420019400ca8642000f400c4a862001c200ca8642000f400ca8642000f400ca86420019600c48a62001ce00ca8642000f400ca8642000f400c4a682001ba00ca8642000f400ca8642000f400ca8642001d800ca8642001d800ca8642000f5⟩)
     (.leaf ⟨1, [272, 306, 64, 66, 82, 84, 100], 0xca8642001f500ca8642001f400ca8642001f500ca8642001f500ca8642001f500ca8642001f500ca8642001f400ca8642001f400ca8642001f400ca8642001f500ca8642001f500ca8642001f400ca8642001f400ca8642001f400ca8642001f400ca8642001f500ca8642001f500ca8642001f500ca8642001f500ca8642001f500ca8642001f5⟩))))

noncomputable def cert7_6 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [50, 100, 101], 0xca86420000c00ca86420000c00c6a8420001600c4a8620001600ca82640001c00ca80642001c0064c20a8002700ac68420001800ac48620001800ca82640001e00ca80642001e008c6a4200018008c4a620001800c8a2640001e00c8a0642001e00ca86420000c00c6a8420001a00c6a8402001a00c4a8620001a00c4a8602001a00ca864200020⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 82, 98, 101], 0xca86420020c00ca86420020d00ca86420020c00ca86420020c00ca86420020d00ca86420020d00ca86420020d00ca86420020c00ca86420020c00ca86420020d00ca86420020d00ca86420020d00ca86420020d00ca86420020c00ca86420020c00ca86420020d00ca86420020c00ca86420020c00ca86420020c00ca86420020c00ca86420020d⟩))
     (.leaf ⟨2, [272, 32, 48, 98, 99, 100, 101], 0xca86420010c00ca86420010c00ca86420010c00ca86420010c00a8c642001c800a8c642001c800c6420a8014b008c4a620017b008c6a420017b00c8a642001b600c8a642001b600ac48620017b00ac68420017b00ca8642001b600ca8642001b600a8c6420016900ca86420010c00ca86420010c00ca86420010c00ca86420010c00ca86420010d⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 67, 84, 100], 0x68420ca014f00ca86420008c00a84c620017500c4a8620012400a8c642000f600a8c642000f600ca86420008c00c84a620017500a4c8620012400c8a642000f600c8a642000f600ca86420008c00ca48620012600ca86420008c00ca86420008c00ca48620012a00ca86420008c00ca86420008c00ca86420013600ca86420013600ca86420008d⟩)
     (.leaf ⟨1, [96, 33, 49, 98, 99, 84, 100, 101], 0xca86420018c00ca86420018c00ca86420018c00ca86420018c00ca86420018d00ca86420018c00ca86420018c00ca86420018d00ca86420018d00ca86420018d00ca86420018d00ca86420018d00ca86420018d00ca86420018d00ca86420018d00ca86420018d00ca86420018c00ca86420018d00ca86420018c00ca86420018d00ca86420018d⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 64, 80, 96], 0xca86420007400c8a64200074006ca84200058004ca8620005800ca86420004c00ca86420004c00a8c64200074006ac84200058004ac8620005800ca86420004c00ca86420004c0068ca42000580048ca620005800ca86420004c00ca86420004c0064ca82000be00ca86420009400ca86420009400ca84620009400ca84620009400ca86420004d⟩)
     (.leaf ⟨2, [272, 306, 96, 66, 82, 98], 0x864ca20022100a64c820022100ca86420014c00ca86420014c00ca86420014c00ca86420014c00c2064a8021f00ca86420014c00ca86420014c00ca8642001e800ca8642001e800ca86420014c00ca86420014c00c8a642001e800c8a642001e800ca86420014d00ca86420020400ca86420020400ca86420020400ca86420020400ca86420014d⟩))
    (.node
     (.leaf ⟨3, [272, 306, 80, 98], 0xca8642000ce008ca642000d200ca8642000cc00ca8642000cc00ca82064014800ca820640148008ac206400d200ac86420014800ac86420014800ca8642000cc00ca8642000cc00c8a642000d400c8a642000d400a8c206400d400a8c206400d400ca8642000cd00ca86420017200ca86420017200ca86420017200ca86420017200ca8642000cd⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 50, 84, 100], 0xca8642001cd00ca8642001cc00ca8642001cd00ca8642001cd00ca8642001cd00ca8642001cd00ca8642001cc00ca8642001cd00ca8642001cd00ca8642001cd00ca8642001cd00ca8642001cd00ca8642001cd00ca8642001cc00ca8642001cc00ca8642001cc00ca8642001cc00ca8642001cc00ca8642001cc00ca8642001cc00ca8642001cd⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [81, 98, 99, 100, 101], 0xca86420002c00ca86420002c00ca86420002c00ca86420002c00a8640c2009500ca8640200680064c20a800810084c20a600810086c20a4008100ca86420002c00864c2a000b700a24c086007b00a26c084007b00ca82640006000a264c8000ab00a28c064007b00ca62840006000a284c6000ab00ca42860006000a286c4000ab00c864a200099⟩)
      (.leaf ⟨1, [272, 289, 323, 80, 99, 101], 0xca86420022c00ca86420022c00ca86420022c00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022c00ca86420022c00ca86420022c00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d00ca86420022d⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 99, 100, 101], 0xca86420012c00ca86420012c00ca86420012c00ca8642001b600ac8642001da00ac8642001da006c420a80177008c420a6017700ca8642001bc00ca8642001d600ca8642001d600ac48620017900ca8642001c000ca86420012c00ca86420012c00ca6842001c000ca86420012c00ca86420012c00ca86420012c00ca86420012c00ca86420012d⟩))
    (.node
     (.leaf ⟨3, [272, 32, 50, 66, 82, 98], 0x864ca20015d00a64c820015d00a84c620015d00ca8642000ac00a864c20012600a864c20012600c64a820015d00c84a620015d00ca8642000ac00c864a20012600c864a20012600ca48620015d00ca8642000ac00ca64820012600ca64820012600ca8642000ac00ca84620012600ca84620012600ca8642000ac00ca8642000ac00ca8642000ad⟩)
     (.leaf ⟨1, [272, 32, 48, 50, 82, 99, 100, 101], 0xca8642001ac00ca8642001ac00ca8642001ac00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ac00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ad00ca8642001ac00ca8642001ac00ca8642001ac00ca8642001ac00ca8642001ac00ca8642001ad⟩)))
   (.node
    (.node
     (.leaf ⟨3, [48, 97, 98, 67, 84, 101], 0xca86420006c0006a42c800c700c6a842000e200ca86420006c00ca86420006c008a642c0014300ca86420006c0042c80a600c3006028ca400bb006048ca200bb00ac8064200e400ca86420006c0020c6a84013d0040c6a82013d00c42a68000af00a2c8064012f00a4c8062012f00ca86420006c0086a0c4200a300a82c640011900a84c6200119⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 82, 100, 101], 0xca86420016c00ca86420016c00a820c64018900a820c64018900ca86420020200ca86420020200ca86420022100ca86420016c00ca86420016c00c8a6420021600c8a6420021600ca86420016c00ca86420016c00ca86420021600ca86420021600ca86420016d00ca86420016c00ca86420016c00ca86420016c00ca86420016c00ca86420016d⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 99, 84, 100], 0x864ca2001e700ca8642000ec00ca8642000ec00c4a8620011000a8c642000fa00a8c642000fa00ca8642000ec00ca8642000ee00ac48620011600c86a42000f400c86a42000f400ca48620016300ca48620011200ca8642000ec00ca8642000ec00a8c2064017b00ca8642000ec00ca8642000ec00ca86420012e00ca86420012e00ca8642000ed⟩)
     (.leaf ⟨1, [272, 306, 64, 82, 98, 100, 101], 0xca8642001ec00ca8642001ec00ca8642001ec00ca8642001ec00ca8642001ed00ca8642001ed00ca8642001ed00ca8642001ec00ca8642001ec00ca8642001ed00ca8642001ed00ca8642001ed00ca8642001ed00ca8642001ec00ca8642001ec00ca8642001ed00ca8642001ed00ca8642001ed00ca8642001ed00ca8642001ed00ca8642001ed⟩))))

noncomputable def cert7_7 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [33, 99, 100, 101], 0xca86420001c00ca86420001c00ca86420001c00c4a8620002c00c2a8640002c00ca86042003a00426c0a8005300428c0a6005300ca48620003000ca28640003000ca86042003c0042ac086005300c84a620003000c82a640003000c8a6042003c00c64a820003000c62a840003000c6a8042003c00ca86420001c00ca86240005b00ca86420005b⟩)
      (.leaf ⟨1, [272, 306, 340, 64, 66, 100], 0xca86420021c00ca86420021c00ca86420021d00ca86420021d00ca86420021d00ca86420021d00ca86420021d00ca86420021c00ca86420021c00ca86420021c00ca86420021c00ca86420021c00ca86420021c00ca86420021c00ca86420021c00ca86420021d00ca86420021d00ca86420021d00ca86420021d00ca86420021d00ca86420021d⟩))
     (.leaf ⟨2, [272, 32, 48, 66, 83, 99], 0x84620ca015f00c8a6420011800ca86420011c00a68c420020900a864c20013c00a864c20013c00a8c6420011800ca86420011c00c68a420020900c864a20013c00c864a20013c008ca6420011200ca86420011c00ca6842001cc00ca6842001cc00ca86420012a00ca86420011c00ca86420011c00ca86420011c00ca86420011c00ca86420011d⟩))
    (.node
     (.leaf ⟨3, [272, 32, 98, 67, 101], 0xca86420009c00c8a6420009a00c6a8420009a00ca86420009c0086ac42000bc0086ac42000bc00a8c642000a200a6c842000a20086ca420016500c86a42000b800c86a42000b800ca86420009c00c8a642000a000ca6482000ba00ca6482000ba00c6a842000a000ca8462000ba00ca8462000ba00ca86420009c00ca86420009c00ca86420009d⟩)
     (.leaf ⟨1, [272, 32, 82, 98, 83, 99, 84, 100], 0xca86420019d00ca86420019c00ca86420019c00ca86420019c00ca86420019d00ca86420019d00ca86420019c00ca86420019c00ca86420019c00ca86420019d00ca86420019d00ca86420019d00ca86420019d00ca86420019d00ca86420019d00ca86420019d00ca86420019d00ca86420019d00ca86420019c00ca86420019c00ca86420019d⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 32, 67, 101], 0xca86420005c00c8a6420009600c6a8420009600ca86420009c0086ac42000b20086ac42000b200a8c6420009600a6c8420009600ac86420009c0086ca42000b20086ca42000b200ca86420005c0086ca420009c00ca6842000b200ca6842000b20068ca420009c00ca8642000b200ca8642000b200ca86420005c00ca86420005c00ca86420005d⟩)
     (.leaf ⟨2, [272, 306, 64, 66, 84, 100], 0xca8642001ee00ca86420015c00ac8642001f400ac8642001f400ac8206401f400ac8206401f400ca86420015c00ca8642001f400ca8642001f400ca8206401f400ca8206401f400ca86420015c00ca86420015c00ca86420015c00ca86420015c00ca86420015d00ca86420021200ca86420021200ca86420021200ca86420021200ca86420015d⟩))
    (.node
     (.leaf ⟨3, [272, 306, 32, 96, 98], 0xac864200174008ca6420017400ca8642000dc00ca8642000dc00ca8642000dc00ca8642000dc00a8c6420017e00ca86420017000ca86420017000ca82064017000ca82064017000c8a6420017000c8a6420017000c8a2064017000c8a2064017000ca8642000dd00ca8642000dc00ca8642000dc00ca8642000dc00ca8642000dc00ca8642000dd⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 67, 84, 101], 0xca8642001dc00ca8642001dd00ca8642001dc00ca8642001dd00ca8642001dd00ca8642001dd00ca8642001dc00ca8642001dd00ca8642001dd00ca8642001dc00ca8642001dc00ca8642001dc00ca8642001dd00ca8642001dc00ca8642001dc00ca8642001dd00ca8642001dc00ca8642001dc00ca8642001dc00ca8642001dc00ca8642001dd⟩))))
  (.node
   (.node
    (.node
     (.leaf ⟨4, [16, 82, 99, 100, 101], 0xca86420003c00ca86420003c00ca86420003c0020a86c400bf004a860c200c7004a862c000c700206c4a800b300208c4a600b300ca86420003c00ac24860006a00ac04862006a00a420c86009d00ca84620007200c8a2640006e00c8a0642006e00ca64820007200c6a2840006e00c6a0842006e00ca42860006c00ca40862006c00ca86420003c⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 66, 83, 100], 0xca8642001c400ca86420013c00ca6842001ce00a6820c4021500a86c42001de00a86c42001de00ac8642001c200ca86420013c00ac4862001ba00c846a20022900c846a20022900ca8642001ca00ca86420013c00ca86420013c00ca86420013c00ca8642001d400ca86420013c00ca86420013c00ca86420013c00ca86420013c00ca86420013d⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 50, 67, 101], 0xca8642000bc00c8a6420012200ca86420012400ca846200128008a6c420013c008a6c420013c00a8c6420012200ac86420012400ac846200128008c6a420013c008c6a420013c00ca8642000bc00ca68420017f00ca68420013e00ca68420013e00ca8642000bc00ca8642000bc00ca8642000bc00ca8642000bc00ca8642000bc00ca8642000bd⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 82, 99, 100, 101], 0xca8642001bc00ca8642001bc00ca8642001bc00ca8642001bd00ca8642001bd00ca8642001bd00ca8642001bd00ca8642001bd00ca8642001bc00ca8642001bd00ca8642001bd00ca8642001bd00ca8642001bd00ca8642001bc00ca8642001bc00ca8642001bd00ca8642001bc00ca8642001bc00ca8642001bc00ca8642001bc00ca8642001bd⟩)))
   (.node
    (.node
     (.leaf ⟨3, [272, 48, 67, 83, 100, 101], 0xca86420007c00ca86420007c00a84c620016300ca84620010600a8c642000ee00a8c642000ee006c4a820014900ca86420007c00ac84620010400c8a642000f000c8a642000f000ca86420007c008ca4620010400ca8642000f000ca8642000f000ca84620010800ca86420007c00ca86420007c00ca86420010a00ca86420010a00ca86420007d⟩)
     (.leaf ⟨2, [272, 306, 32, 64, 82, 98], 0xca86420020c00c8a6420017600ca86420017c00ca86420017c00ca86420021800ca86420021800a8c6420017600ca86420017c00ca86420017c00ac86420021800ac864200218008ca64200204008ca6420020400ca86420017c00ca86420017c00ca86420017d00ca86420017c00ca86420017c00ca86420017c00ca86420017c00ca86420017d⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 96, 101], 0xca8642000fc00ca8642000fe00ca6842000fe004ca8620014400ca8642000fc00ca8642000fc00ac8642000fe00ac6842000fe004ac8620014400ca8642000fc00ca8642000fc00ca4208601ff0048ca620014600ca8642000fc00ca8642000fc0046ca820014600ca8642000fc00ca8642000fc00ca8642001e200ca8642001e200ca8642000fd⟩)
     (.leaf ⟨1, [272, 306, 64, 80, 66, 82, 101], 0xca8642001fc00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fc00ca8642001fc00ca8642001fc00ca8642001fc00ca8642001fc00ca8642001fc00ca8642001fc00ca8642001fc00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fd00ca8642001fd⟩))))

noncomputable def cert7_8 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨8, [101], 0xca86420000200ca86420000400ca68420000400ca48620000400ca28640000400ca08642000400ac86420000400ac68420000400ac48620000400ac28640000400ac08642000400ca86420000600ca84620000600ca82640000600ca80642000600ca64820000600ca62840000600ca60842000600ca42860000600ca40862000600ca208640006⟩)
      (.leaf ⟨1, [272, 306, 32, 96, 66, 82, 100, 101], 0xca86420020200ca86420020200ca86420020300ca86420020300ca86420020200ca86420020200ca86420020300ca86420020200ca86420020200ca86420020300ca86420020300ca86420020200ca86420020200ca86420020300ca86420020300ca86420020300ca86420020200ca86420020200ca86420020200ca86420020200ca864200203⟩))
     (.leaf ⟨2, [272, 32, 98, 67, 83, 100, 101], 0xca86420010200ca864200102004a8c620014d00ca864200102006a8c42001aa006a8c42001aa00c46a820015100ca864200102008c6a420016d00c86a42001a200c86a42001a200ca86420010200ac68420016d00ca6842001a200ca6842001a200c6a8420019c00ca8642001a400ca8642001a400ca86420010200ca86420010200ca864200103⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 99, 100, 101], 0xca86420008200ca86420008200ca86420008200ca48620010c00ac8642000f600ac8642000f600c64a82000df00c84a62000df00ca48620010e00ca8642000f200ca8642000f200ac4862000db00ca48620011000ca86420008200ca86420008200ca46820011000ca86420008200ca86420008200ca86420012c00ca86420012c00ca864200083⟩)
     (.leaf ⟨2, [272, 289, 48, 64, 80, 96], 0xca86420022a00c8a6420022a00c6a8420022a00ca86420018200ca86420018200ca86420018200a8c6420022a00a6c8420022a00ca86420018200ca86420018200ca8642001820086ca420022a00ca86420018200ca86420018200ca86420018200ca86420018200ca86420018200ca86420018200ca86420018300ca86420018300ca864200183⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 64, 100, 101], 0xca86420004200ca86420004200ca68420005000ca48620005000ac86420004a00ac86420004a00c64a82000d900ac68420007800ac48620007800ca86420004800ca86420004800ca68420007a00ca48620007a00ca86420004200ca86420004200ca64820009c00ca86420007e00ca86420007e00ca84620007e00ca84620007e00ca864200043⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 80, 100, 101], 0xca86420014200ca86420014200ca8642001d600ca8462001d600ca8642001e400ca8642001e40064c20a8017d00ca8642001d800ca8462001d800ca86420014200ca86420014200c8a642001d800c8a462001d800ca86420014200ca86420014200ca8642001e000ca86420014200ca86420014200ca86420014200ca86420014200ca864200143⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 64, 84, 100], 0x86420ca014d00ca8642000c200ca86420012e00ca84620012e00a8c6420014400a8c6420014400ca8642000c200ac86420012e00ac84620012e00c8a6420014400c8a6420014400ca86420013600ca84620013600ca8642000c200ca8642000c200ca82064016900ca8642000c200ca8642000c200ca8642000c200ca8642000c200ca8642000c3⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 66, 99, 84, 100], 0xca8642001c300ca8642001c200ca8642001c200ca8642001c300ca8642001c300ca8642001c300ca8642001c200ca8642001c300ca8642001c300ca8642001c300ca8642001c300ca8642001c300ca8642001c200ca8642001c200ca8642001c200ca8642001c300ca8642001c200ca8642001c200ca8642001c200ca8642001c200ca8642001c3⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [272, 80, 101], 0xca86420002200c8a6420004200c6a8420004200c4a8620004200ca86420004000ca86420004000c8a6420004400c6a8420004400c4a8620004400ca86420002200ca8642000220086ca42000520084ca620005200ca86420004600ca8642000460064ca820005200ca68420004600ca68420004600ca48620004600ca48620004600ca864200023⟩)
      (.leaf ⟨1, [272, 306, 340, 32, 64, 98, 100], 0xca86420022200ca86420022200ca86420022200ca86420022200ca86420022300ca86420022300ca86420022300ca86420022300ca86420022300ca86420022200ca86420022200ca86420022300ca86420022300ca86420022200ca86420022200ca86420022300ca86420022200ca86420022200ca86420022200ca86420022200ca864200223⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 83, 100, 101], 0xca86420012200ca864200122004a8c620020500ca8462001ac00a8c642001ce00a8c642001ce0046c20a801f700ca864200122008c6a420021500c8a642001d000c8a642001d000ca8642001aa00ac68420021700ac6842001c400ac6842001c400ca86420012200ca86420012200ca86420012200ca86420012200ca86420012200ca864200123⟩))
    (.node
     (.leaf ⟨3, [272, 32, 66, 83, 100, 101], 0xca8642000a200ca8642000a20084ac6200151006a8c420016b00a86c420011600a86c4200116004c6a820014d00ca8642000a200ac86420010400c86a420011800c86a4200118008c6a420010200ca8642000a200ac68420012200ac68420012200ca86420016d00ca86420011a00ca86420011a00ca8642000a200ca8642000a200ca8642000a3⟩)
     (.leaf ⟨1, [272, 32, 48, 98, 67, 99, 84, 101], 0xca8642001a200ca8642001a300ca8642001a200ca8642001a200ca8642001a300ca8642001a300ca8642001a200ca8642001a300ca8642001a300ca8642001a300ca8642001a300ca8642001a200ca8642001a300ca8642001a300ca8642001a300ca8642001a300ca8642001a200ca8642001a200ca8642001a200ca8642001a200ca8642001a3⟩)))
   (.node
    (.node
     (.leaf ⟨3, [97, 50, 66, 83, 100, 101], 0xca86420006200ca8642000620084a20c600fd00a6820c400fd00ca8642000620064a82c00131002c640a800f900ca864200062002c860a400930084c60a2008700842c6a00119002ca4086009300ca86420006200a6c4082008700a62c480011900ca864200062008c4a06200f500c82a460011500ac6804200f500ca28640011500ca8642000e8⟩)
     (.leaf ⟨2, [272, 306, 32, 82, 98], 0xca8642001fe008ca6420016a00ca86420016200ca86420016200ca86420017000ca864200170008ac6420016a00ca86420016200ca86420016200ac86420017000ac86420017000ca86420016e00ca86420016e00ca86420017c00ca86420017c00ca86420016300ca86420016200ca86420016200ca86420016200ca86420016200ca864200163⟩))
    (.node
     (.leaf ⟨2, [80, 97, 98, 67, 83, 100, 101], 0xca8642000e200ca8642000e2000a842c600c700ca8642000e200ca8642000e200ca08642018a0042c60a800c300ca8642000e20082c60a4012f0084c60a2012f00ca8642000e200ca8642000e200a02c684011100a04c68201110042ca68001d30020ca86401cb0040ca86201cb00c42a860010d00a680c42010500862ca4001af00864ca2001af⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 96, 101], 0xca8642001e200ca8642001e300ca8642001e300ca8642001e300ca8642001e200ca8642001e200ca8642001e300ca8642001e300ca8642001e300ca8642001e200ca8642001e200ca8642001e300ca8642001e300ca8642001e200ca8642001e200ca8642001e300ca8642001e200ca8642001e200ca8642001e200ca8642001e200ca8642001e3⟩))))

noncomputable def cert7_9 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [67, 83, 100, 101], 0xca86420001200ca86420001200a8420c6002500ca86420002800ca86240002800ca86042002800c6420a8002500ca86420001200ac68420002800ac68240002800ac68042002800ca864200012008c6a4200028008c6a2400028008c6a0420028006a8c4200028006a8c2400028006a8c042002800ca86420003600ca86402003600ca862040036⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 66, 84, 100], 0xca86420021300ca86420021200ca86420021300ca86420021300ca86420021300ca86420021300ca86420021200ca86420021300ca86420021300ca86420021300ca86420021300ca86420021200ca86420021200ca86420021200ca86420021200ca86420021300ca86420021200ca86420021200ca86420021200ca86420021200ca864200213⟩))
     (.leaf ⟨2, [272, 32, 48, 98, 67, 83, 99], 0x864ca2001fd00a64c82001fd00ca86420011200ca86420011200a86c42001d200a86c42001d200c4620a801f100ca86420011200ca8642001a800c864a2001c200c864a2001c200ca86420011200c8a642001a800ca6482001c200ca6482001c200ca86420016f00ca86420011200ca86420011200ca86420011200ca86420011200ca864200113⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 80, 84, 101], 0xca86420009200a6420c8017100ca6842000f400c4a8620013400ac8642000fe00ac8642000fe00ca86420009200ca8642000f600c4a8620013600ca86420009200ca86420009200ca8642000fa00c4a8620013800ca86420009200ca86420009200c4a6820013c00ca86420009200ca86420009200ca86420014400ca86420014400ca864200093⟩)
     (.leaf ⟨1, [272, 48, 64, 80, 99, 84, 100, 101], 0xca86420019200ca86420019200ca86420019200ca86420019300ca86420019300ca86420019300ca86420019200ca86420019300ca86420019300ca86420019200ca86420019200ca86420019300ca86420019300ca86420019200ca86420019200ca86420019300ca86420019200ca86420019200ca86420019300ca86420019300ca864200193⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 48, 67, 101], 0xca86420005200c8a6420007800ca86420007a00ca4862000a400a8c6420008400a8c6420008400a8c6420007800ac86420007a00ac4862000a400c8a6420008400c8a6420008400ca8642000520084ca620009c00ca86420008800ca86420008800ca8462000a800ca86420005200ca86420005200ca8642000b200ca8642000b200ca864200053⟩)
     (.leaf ⟨2, [272, 306, 80, 66, 82, 101], 0xca86420015200c8a642001f000a820c64022f00a820c64022f00ca8206401f600ca8206401f600c8a642001f400ca86420015200ca86420015200ca86420015200ca86420015200ca86420015200ca86420015200ca8642001fc00ca8642001fc00ca86420015300ca86420020800ca86420020800ca86420020800ca86420020800ca864200153⟩))
    (.node
     (.leaf ⟨3, [272, 306, 64, 82, 101], 0xca8642000d200ca864200154008a20c640185008a20c64018500ca82064015000ca82064015000ca86420015600ca8642000d200ca8642000d200ca82064015200ca82064015200ca86420015e00ca86420015e00ca8642000d200ca8642000d200ca8642000d300ca86420017800ca86420017800ca86420017800ca86420017800ca8642000d3⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 50, 67, 84, 100], 0xca8642001d300ca8642001d200ca8642001d300ca8642001d200ca8642001d300ca8642001d300ca8642001d200ca8642001d300ca8642001d200ca8642001d300ca8642001d300ca8642001d200ca8642001d300ca8642001d200ca8642001d200ca8642001d200ca8642001d200ca8642001d200ca8642001d200ca8642001d200ca8642001d3⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [65, 82, 99, 100, 101], 0xca86420003200ca86420003200ca8642000320028a60c40059004a860c200590042a86c000c5006c420a800590082c40a6007f00ca86420003200ca82640006400ca86402006a00a4c2086007f00c8a4620006400ca86420003200c8a6204006a00ca64820006600c862a40006600a842c6000a100ca84260006200ca84620006e00c8a2640006e⟩)
      (.leaf ⟨1, [272, 289, 323, 48, 96, 99], 0xca86420023300ca86420023200ca86420023200ca86420023200ca86420023200ca86420023200ca86420023300ca86420023300ca86420023300ca86420023300ca86420023300ca86420023300ca86420023200ca86420023200ca86420023200ca86420023200ca86420023200ca86420023200ca86420023300ca86420023300ca864200233⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 67, 101], 0xca86420013200ca86420013400ca68420013400ca48620014000ac86420014600ac86420014600ac86420013400ac68420013400ac48620014000ca86420014600ca86420014600ca86420013200ca86420013e00ca86420013200ca86420013200ca68420013e00ca86420013200ca86420013200ca86420013200ca86420013200ca864200133⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 67, 101], 0xca8642000b200c8a642000b000ca8642000b400ca8462000ba00a8c642000c400a8c642000c400a8c642000b000ac8642000b400ac8462000ba00c8a642000c400c8a642000c400ca8642000b2008ca642000b800ca86420013200ca86420013200ca8642000bc00ca8642000b200ca8642000b200ca8642000b200ca8642000b200ca8642000b3⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 67, 84, 100, 101], 0xca8642001b200ca8642001b200ca8642001b300ca8642001b300ca8642001b300ca8642001b300ca8642001b200ca8642001b300ca8642001b300ca8642001b300ca8642001b300ca8642001b200ca8642001b300ca8642001b200ca8642001b200ca8642001b300ca8642001b200ca8642001b200ca8642001b200ca8642001b200ca8642001b3⟩)))
   (.node
    (.node
     (.leaf ⟨3, [16, 98, 67, 83, 100, 101], 0xca86420007200ca8642000720020a84c600bf00ca864200072006a840c20143006a842c0014300204c6a800b300ca86420007200820c6a400b90084c60a2012f0084c62a0012f00ca86420007200a20c68400b900a4c6082012f00a4c6280012f0020ca864013f00c4a8062012d00c4a8260012d006a8c042010b006a8c240010b00ca864200072⟩)
     (.leaf ⟨2, [272, 306, 32, 80, 98], 0xca8642000de008ca6420017800ca86420017200ca86420017200ca82064017000ca820640170008ac2064017800ac86420017000ac86420017000ca86420017200ca86420017200c8a6420017c00c8a6420017c00a8c2064017c00a8c2064017c00ca86420017300ca86420017200ca86420017200ca86420017200ca86420017200ca864200173⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 99, 100, 101], 0xca8642000f200ca8642000f200ca8642000f200c4a862001b600ca86420019800ca86420019800ca86420019200ca68420019200c4a862001b800ca8642000f200ca8642000f200c86a420019200c48a62001b800ca8642000f200ca8642000f200c46a82001b800ca8642000f200ca8642000f200ca8642001d600ca8642001d600ca8642000f3⟩)
     (.leaf ⟨1, [272, 306, 64, 66, 82, 84, 101], 0xca8642001f200ca8642001f300ca8642001f300ca8642001f300ca8642001f300ca8642001f300ca8642001f200ca8642001f200ca8642001f200ca8642001f300ca8642001f300ca8642001f200ca8642001f200ca8642001f200ca8642001f200ca8642001f300ca8642001f300ca8642001f300ca8642001f300ca8642001f300ca8642001f3⟩))))

noncomputable def cert7_10 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [83, 100, 101], 0xca86420000a00ca86420000a00a8420c6002500ca84620001600ca82640001600ca80642001600c6420a8002500ca86420000a00ac64820001600ac62840001600ac60842001600ca86420001200ca86420001800ca86240001800ca86042001800ac68420001800ac68240001800ac68042001800ca86420001e00ca86402001e00ca86204001e⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 82, 100, 101], 0xca86420020a00ca86420020a00ca86420020b00ca86420020b00ca86420020b00ca86420020b00ca86420020b00ca86420020a00ca86420020a00ca86420020b00ca86420020b00ca86420020b00ca86420020b00ca86420020a00ca86420020a00ca86420020b00ca86420020a00ca86420020a00ca86420020a00ca86420020a00ca86420020b⟩))
     (.leaf ⟨2, [272, 32, 48, 67, 83, 100, 101], 0xca86420010a00ca86420010a00a84c620017d00ca8642001a400a8c642001b000a8c642001b0006c4a820016100ca86420010a00ac8642001a200c8a642001b400c8a642001b400ca86420010a008ca642001a200ca8642001b400ca8642001b400ca8642001aa00ca86420010a00ca86420010a00ca86420010a00ca86420010a00ca86420010b⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 67, 100, 101], 0xca86420008a00ca86420008a008a4c620017100ca48620012000ac8642000fa00ac8642000fa006c4a820017100ca8642000f000ac48620012200c8a642000f400c8a642000f400ca86420008a00ca48620012400ca86420008a00ca86420008a00ca48620012800ca86420008a00ca86420008a00ca86420013400ca86420013400ca86420008b⟩)
     (.leaf ⟨1, [96, 97, 50, 82, 99, 84, 100, 101], 0xca86420018a00ca86420018a00ca86420018a00ca86420018b00ca86420018a00ca86420018a00ca86420018a00ca86420018b00ca86420018a00ca86420018b00ca86420018b00ca86420018b00ca86420018b00ca86420018b00ca86420018b00ca86420018a00ca86420018b00ca86420018b00ca86420018b00ca86420018b00ca86420018b⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 64, 80, 84, 101], 0xca86420004a00a64c82000dd00c6a8420008a00c4a8620008a00ac86420007600ac86420007600ca86420004a00c6a8420008c00c4a8620008c00ca86420004a00ca86420004a00c6a8420008e00c4a8620008e00ca86420004a00ca86420004a0064ca82000bc00ca86420009200ca86420009200ca84620009200ca84620009200ca86420004b⟩)
     (.leaf ⟨2, [272, 306, 96, 66, 82, 100, 101], 0xca86420014a00ca86420014a00a820c64018900a820c64018900ca86420014a00ca86420014a00c20a864021f00ca86420014a00ca86420014a00c8a206401fa00c8a206401fa00ca86420014a00ca86420014a00ca8206401fa00ca8206401fa00ca86420014b00ca86420020200ca86420020200ca86420020200ca86420020200ca86420014b⟩))
    (.node
     (.leaf ⟨3, [272, 306, 96, 98], 0xac8642000d0008ca642000d000ca8642000ca00ca8642000ca00ca8642000ca00ca8642000ca00a8c6420015800ca86420014800ca86420014800ca82064014800ca82064014800c8a6420014800c8a6420014800c8a2064014800c8a2064014800ca8642000cb00ca8642000dc00ca8642000dc00ca8642000dc00ca8642000dc00ca8642000cb⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 66, 67, 83, 100], 0xca8642001cb00ca8642001ca00ca8642001cb00ca8642001cb00ca8642001cb00ca8642001cb00ca8642001cb00ca8642001ca00ca8642001ca00ca8642001cb00ca8642001cb00ca8642001ca00ca8642001ca00ca8642001ca00ca8642001ca00ca8642001cb00ca8642001ca00ca8642001ca00ca8642001ca00ca8642001ca00ca8642001cb⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [97, 98, 99, 100, 101], 0xca86420002a00ca86420002a00ca86420002a00ca86420002a00ca86420002a00a8642c000c900642c0a8005500842c0a6005500862c0a4005500864c0a2005500ca86420006800a42c086005500a62c084005500a64c082005500c8a6420006800a82c064005500a84c062005500c6a8420006800a86c042005500c4a8620006800c2a86400068⟩)
      (.leaf ⟨1, [272, 289, 48, 64, 80, 96, 101], 0xca86420022a00ca86420022b00ca86420022b00ca86420022a00ca86420022a00ca86420022a00ca86420022b00ca86420022b00ca86420022a00ca86420022a00ca86420022a00ca86420022b00ca86420022a00ca86420022a00ca86420022a00ca86420022a00ca86420022a00ca86420022a00ca86420022b00ca86420022b00ca86420022b⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 66, 83, 99], 0x84620ca01f300c8a642001ae00ca86420012a00a68c420020900a864c2001ca00a864c2001ca00a8c642001ae00ca86420012a00c68a420020900c864a2001ca00c864a2001ca004ca8620020500ca86420012a00ca6482001d200ca6482001d200ca86420012a00ca86420012a00ca86420012a00ca86420012a00ca86420012a00ca86420012b⟩))
    (.node
     (.leaf ⟨3, [272, 32, 50, 66, 98, 101], 0xca8642000aa0064ac82001530084ac620015300ca8642000aa0086a4c20012a0086a4c20012a00ac86420010800ac68420010800c86a420016f00c864a20011200c864a20011200ca48620015b00ca8642000aa00ca64820012400ca64820012400ca8642000aa00ca84620012400ca84620012400ca8642000aa00ca8642000aa00ca8642000ab⟩)
     (.leaf ⟨1, [272, 32, 48, 50, 67, 83, 100, 101], 0xca8642001aa00ca8642001aa00ca8642001ab00ca8642001ab00ca8642001ab00ca8642001ab00ca8642001ab00ca8642001aa00ca8642001ab00ca8642001ab00ca8642001ab00ca8642001aa00ca8642001ab00ca8642001ab00ca8642001ab00ca8642001aa00ca8642001aa00ca8642001aa00ca8642001aa00ca8642001aa00ca8642001ab⟩)))
   (.node
    (.node
     (.leaf ⟨3, [64, 81, 82, 99, 100, 101], 0xca86420006a00ca86420006a00ca86420006a0020a86c400c50040a86c200c50042a86c000c3006c420a800c70080c42a600c100ca86420006a00ca86420006a00ac0842600e200a42c08600af0062ca08401390064ca082013900ca86420006a00802ca64012900804ca62012900ca8604200e400c860a42009b00c62a840011100c64a8200111⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 82, 101], 0xca86420016a00ca86420016c00a820c64018900a820c64018900ac86420017600ac86420017600ca86420020000ca86420016a00ca86420016a00ca86420020800ca86420020800ca86420016a00ca86420016a00ca86420021400ca86420021400ca86420016b00ca86420016a00ca86420016a00ca86420016a00ca86420016a00ca86420016b⟩))
    (.node
     (.leaf ⟨2, [16, 32, 49, 50, 84, 100, 101], 0xca8642000ea00ca8642000ea00042a8c601e100260a8c401e100460a8c201e100642a8c001e100ca8642000ea00042c8a601e100260c8a401e100460c8a201e100642c8a001e100042ca8601e100260ca8401e100460ca8201e100642ca8001e100ca8642000ea00ca8642000ea00ca8426001a100ca8604201a100ca8642000ea00ca8642000ea⟩)
     (.leaf ⟨1, [272, 306, 64, 82, 98, 101], 0xca8642001ea00ca8642001eb00ca8642001ea00ca8642001ea00ca8642001eb00ca8642001eb00ca8642001eb00ca8642001ea00ca8642001ea00ca8642001eb00ca8642001eb00ca8642001eb00ca8642001eb00ca8642001ea00ca8642001ea00ca8642001eb00ca8642001eb00ca8642001eb00ca8642001eb00ca8642001eb00ca8642001eb⟩))))

noncomputable def cert7_11 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [81, 82, 99, 100], 0xca86420002e00ca86420001a00ca86420001a00c4a8620003000c2a8640003000a4286c0005f00a8c4260003000a6c4280003000ca86420001a00ca86420001a00c8642a0005f00a42c086004f0084ca62000340082ca640003400c8a604200380064ca82000340062ca840003400c6a8042003800c86a042004f00a4c2086003800a2c40860038⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 80, 66, 98, 101], 0xca86420021a00ca86420021b00ca86420021a00ca86420021a00ca86420021b00ca86420021b00ca86420021b00ca86420021b00ca86420021b00ca86420021a00ca86420021a00ca86420021a00ca86420021a00ca86420021a00ca86420021a00ca86420021b00ca86420021a00ca86420021a00ca86420021a00ca86420021a00ca86420021b⟩))
     (.leaf ⟨2, [272, 32, 48, 66, 83, 100, 101], 0xca86420011a00ca86420011a0084ac620017700a68c420017700a8c642001be00a8c642001be0064ca82001e900ca86420011a00ac8462001a200c8a462001c400c8a462001c4008ca642001a200ca86420011a00ca8642001c400ca8642001c400ca86420016d00ca86420011a00ca86420011a00ca86420011a00ca86420011a00ca86420011b⟩))
    (.node
     (.leaf ⟨3, [272, 32, 98, 83, 100, 101], 0xca86420009a00ca86420009a004a8c620014d00ca86420009a00a68c420012400a68c420012400c46a820015100ca86420009a008c6a420016b00c86a420011000c86a420011000ca86420010200a6c8420016700ca68420010e00ca68420010e00ca68420010400ca84620011400ca84620011400ca86420009a00ca86420009a00ca86420009b⟩)
     (.leaf ⟨1, [272, 32, 98, 99, 84, 100, 101], 0xca86420019a00ca86420019a00ca86420019a00ca86420019a00ca86420019b00ca86420019b00ca86420019a00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019b00ca86420019a00ca86420019a00ca86420019b⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 32, 99, 100, 101], 0xca86420005a00ca86420005a00ca86420005a00ca86420009800a86c42000b600a86c42000b6006c4a82000d3008c4a62000d300ca86420009e00c86a42000ae00c86a42000ae00ac4862000d300c8a6420009e00ca6842000ae00ca6842000ae00c6a8420009e00ca8642000ae00ca8642000ae00ca86420005a00ca86420005a00ca86420005b⟩)
     (.leaf ⟨2, [272, 306, 64, 66, 100, 101], 0xca86420015a00ca86420015a00ac8642001f200ac8642001f200ac8206401f200ac8206401f200ca8642001ee00ca8642001f000ca8642001f000ca8206401f000ca8206401f000ca86420015a00ca86420015a00ca86420015a00ca86420015a00ca86420015b00ca86420021000ca86420021000ca86420021000ca86420021000ca86420015b⟩))
    (.node
     (.leaf ⟨3, [272, 306, 32, 82, 101], 0xca8642000da00c8a6420016600a820c64018700a820c64018700ac8642000de00ac8642000de00c8a6420016800ca8642000da00ca8642000da00ca86420017400ca86420017400ca86420016a00ca86420016a00ca86420017800ca86420017800ca8642000db00ca8642000da00ca8642000da00ca8642000da00ca8642000da00ca8642000db⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 83, 84, 101], 0xca8642001da00ca8642001db00ca8642001db00ca8642001db00ca8642001db00ca8642001db00ca8642001da00ca8642001da00ca8642001db00ca8642001da00ca8642001da00ca8642001db00ca8642001db00ca8642001da00ca8642001da00ca8642001db00ca8642001da00ca8642001da00ca8642001da00ca8642001da00ca8642001db⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [16, 98, 99, 100, 101], 0xca86420003a00ca86420003a00ca86420003a00ca86420003a00c2a8640006800c0a86420068002064ca800a9002084ca600a9002086ca400a900864c0a200b700864c2a000b70020a4c8600a90020a6c8400a900a64c08200b700a64c28000b70020a8c6400a900a84c06200b700a84c26000b700a86c04200b700a86c24000b700ca86420003a⟩)
      (.leaf ⟨1, [272, 289, 323, 340, 48, 99], 0xca86420023a00ca86420023a00ca86420023a00ca86420023b00ca86420023b00ca86420023b00ca86420023b00ca86420023b00ca86420023a00ca86420023a00ca86420023a00ca86420023b00ca86420023a00ca86420023a00ca86420023a00ca86420023a00ca86420023a00ca86420023a00ca86420023b00ca86420023b00ca86420023b⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 82, 99, 100], 0xca8642001bc00ca86420013a00ca86420013a00ca4862001b800ac4862001de00ac4862001de00ca8642001be00ca6842001be00ca86420013a00c86a42001e000c86a42001e000a4c2086017900ca8462001ba00ca86420013a00ca86420013a00ca6482001ba00ca86420013a00ca86420013a00ca86420013a00ca86420013a00ca86420013b⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 66, 99, 101], 0xca8642000ba00c8a6420011400ca8642000ba00ca84620011000a8c4620013c00a8c4620013c00ac86420011a0084c20a6017900ac84620011800c8a6420013a00c8a6420013a00c8a6420011600ca8642000ba00ca68420014000ca68420014000ca86420012800ca8642000ba00ca8642000ba00ca8642000ba00ca8642000ba00ca8642000bb⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 98, 67, 83, 100], 0xca8642001bb00ca8642001ba00ca8642001bb00ca8642001ba00ca8642001bb00ca8642001bb00ca8642001bb00ca8642001ba00ca8642001bb00ca8642001bb00ca8642001bb00ca8642001ba00ca8642001bb00ca8642001ba00ca8642001ba00ca8642001bb00ca8642001ba00ca8642001ba00ca8642001ba00ca8642001ba00ca8642001bb⟩)))
   (.node
    (.node
     (.leaf ⟨3, [272, 48, 67, 99, 101], 0xca86420007a006a4c820014900ca86420007a00ca4862000a600a8c6420008e00a8c6420008e00ac86420007c00c84a62001630086c20a4015700c86a42000ec00c86a42000ec00ca86420007a00c8a462000a000ca68420008a00ca68420008a00ca8462000aa00ca86420007a00ca86420007a00ca8642000b400ca8642000b400ca86420007b⟩)
     (.leaf ⟨2, [272, 306, 32, 64, 82, 84, 101], 0xca86420017a00ac86420022300ac86420020e00ac86420020e00ac82064020200ac82064020200ca86420017a00ca86420017a00ca86420017a00c864a20018900c864a20018900ca20864023500ca20864023500ca86420017a00ca86420017a00ca86420017b00ca86420017a00ca86420017a00ca86420017a00ca86420017a00ca86420017b⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 67, 84, 101], 0xca8642000fa00c8a6420019400ca8642000fa00c4a862001d0008a64c200227008a64c20022700ca8642000fa00ca8642000fb00c4a862001d200ca8642000fa00ca8642000fa00ca8642000fa004c8a62001ca00ca8642000fa00ca8642000fa00c4a682001d400ca8642000fa00ca8642000fa00ca8642001dc00ca8642001dc00ca8642000fb⟩)
     (.leaf ⟨1, [272, 306, 64, 80, 66, 98, 100, 101], 0xca8642001fa00ca8642001fa00ca8642001fa00ca8642001fa00ca8642001fb00ca8642001fb00ca8642001fb00ca8642001fb00ca8642001fb00ca8642001fa00ca8642001fa00ca8642001fa00ca8642001fa00ca8642001fa00ca8642001fa00ca8642001fb00ca8642001fb00ca8642001fb00ca8642001fb00ca8642001fb00ca8642001fb⟩))))

noncomputable def cert7_12 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨7, [67, 101], 0xca86420000600c8a6420000a00c6a8420000a00ca48620000c00ca28640000c00ca08642000c00a8c6420000a00a6c8420000a00ac48620000c00ac28640000c00ac08642000c00ca86420000600864ca20000c00862ca40000c00860ca42000c00684ca20000c00682ca40000c00680ca42000c00ca86420000e00ca86402000e00ca86204000e⟩)
      (.leaf ⟨1, [272, 306, 32, 80, 82, 98, 101], 0xca86420020600ca86420020700ca86420020600ca86420020600ca86420020700ca86420020700ca86420020700ca86420020600ca86420020600ca86420020600ca86420020600ca86420020700ca86420020700ca86420020700ca86420020700ca86420020700ca86420020600ca86420020600ca86420020600ca86420020600ca864200207⟩))
     (.leaf ⟨2, [272, 32, 66, 82, 99, 100, 101], 0xca86420010600ca86420010600ca86420010600a86c420016f00a86c42001a800a86c42001a8006c4a820015f008c4a62001f100ca86420010600c86a42001ac00c86a42001ac00ac4862001f100ca86420010600ca6842001ac00ca6842001ac00ca86420019e00ca8462001a400ca8462001a400ca86420010600ca86420010600ca864200107⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 83, 100, 101], 0xca86420008600ca864200086008a4c620017100ca48620011400ac6842000f400ac6842000f4006c4a820017100ca86420008600ac46820011400ca8642000f400ca8642000f400ca8642000f000ca48620011800ca86420008600ca86420008600ac46820011800ca86420008600ca86420008600ca86420013000ca86420013000ca864200087⟩)
     (.leaf ⟨2, [272, 289, 323, 48, 96], 0xac86420023400ca86420023200ca86420023200ca86420018600ca86420018600ca86420018600ac86420023600ac86420023600ca86420018800ca86420018800ca86420018800ca86420018700ca86420018600ca86420018600ca86420018600ca86420018600ca86420018600ca86420018600ca86420018700ca86420018700ca864200187⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 64, 80, 101], 0xca86420004600ca86420004800c6a8420007e00c4a8620007e00ca86420007400ca86420007400ca86420004a00c6a8420008000c4a8620008000ca86420004600ca86420004600c6a8420008400c4a8620008400ca86420004600ca8642000460064ca82000b200ca86420005800ca86420005800ca84620005800ca84620005800ca864200047⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 80, 67, 101], 0xca86420014600c8a642001d800c6a842001d800ca4862001e00086a4c20022b0086a4c20022b00ca8642001dc00ca6842001dc0086c20a4020d00ca86420014600ca86420014600ca86420014600c8a642001de00ca86420014600ca86420014600c6a842001de00ca86420014600ca86420014600ca86420014600ca86420014600ca864200147⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 64, 80, 101], 0xca8642000c600ca86420014200ca68420014200ca48620014200a864c20018300a864c20018300ca86420014400ca68420014400ca48620014400ca8642000c600ca8642000c600ca86420014600ca84620014600ca8642000c600ca8642000c600ca64820014600ca8642000c600ca8642000c600ca8642000c600ca8642000c600ca8642000c7⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 66, 67, 100, 101], 0xca8642001c600ca8642001c600ca8642001c700ca8642001c700ca8642001c700ca8642001c700ca8642001c700ca8642001c700ca8642001c700ca8642001c700ca8642001c700ca8642001c600ca8642001c600ca8642001c600ca8642001c600ca8642001c700ca8642001c600ca8642001c600ca8642001c600ca8642001c600ca8642001c7⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [272, 64, 101], 0xca86420002600ca86420004200ca68420004e00ca48620004e00ac86420004600ac86420004600ac86420004200ac68420004e00ac48620004e00ca86420004600ca86420004600ca68420005200ca48620005200ca86420002600ca86420002600ca64820005c00ca86420005600ca86420005600ca84620005600ca84620005600ca864200027⟩)
      (.leaf ⟨1, [272, 289, 64, 80, 96, 100, 101], 0xca86420022600ca86420022600ca86420022700ca86420022600ca86420022600ca86420022600ca86420022700ca86420022700ca86420022600ca86420022600ca86420022600ca86420022700ca86420022600ca86420022600ca86420022600ca86420022700ca86420022700ca86420022700ca86420022700ca86420022700ca864200227⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 67, 83, 99], 0x84620ca01f500a4620c801f500ca86420012600a86c420021300a86c42001c800a86c42001c800c4620a801f500ca86420012600c86a420021300c86a42001c800c86a42001c800ca86420012600ca68420021300ca6842001c800ca6842001c800ca86420012600ca86420012600ca86420012600ca86420012600ca86420012600ca864200127⟩))
    (.node
     (.leaf ⟨3, [272, 32, 50, 98, 100, 101], 0xca8642000a600ca8642000a6004a8c620014d00ca8642000a600a86c420012a00a86c420012a0064c20a8015700ca684200104008c6a420016b00c864a20011000c864a20011000c86a420010400ac68420016b00ca64820011000ca64820011000ca8642000a600ca84620012000ca84620012000ca8642000a600ca8642000a600ca8642000a7⟩)
     (.leaf ⟨1, [272, 32, 48, 82, 98, 83, 99, 100], 0xca8642001a700ca8642001a600ca8642001a600ca8642001a600ca8642001a700ca8642001a700ca8642001a700ca8642001a600ca8642001a600ca8642001a700ca8642001a700ca8642001a700ca8642001a700ca8642001a700ca8642001a700ca8642001a700ca8642001a600ca8642001a600ca8642001a600ca8642001a600ca8642001a7⟩)))
   (.node
    (.node
     (.leaf ⟨3, [33, 98, 67, 83, 100, 101], 0xca86420006600ca8642000660024a80c6005900ca864200066006a840c200910062a84c0013b0042c60a8007f00ca864200066008c620a40091008c640a200f500482c6a0011700ca86420006600ac62084009100ac6408200f5004a2c680011700ca8206400ff00ca8406200f300c42a860010f00ca86420006600c4a862000e400ca864200103⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 100, 101], 0xca86420016600ca86420016600ac86420020000ac86420020000ac82064017a00ac82064017a00ca86420022100ca86420016c00ca86420016c00c8a6420020a00c8a6420020a00ca86420016600ca86420016600ca86420021000ca86420021000ca86420016700ca86420016600ca86420016600ca86420016600ca86420016600ca864200167⟩))
    (.node
     (.leaf ⟨2, [48, 97, 98, 99, 84, 100, 101], 0xca8642000e600ca8642000e600ca8642000e600ca8642000e600ca8642000e600a8642c001e300ca8642000e60042c80a6013700602c8a4012500604c8a2012500ca86042018a0042ca086013700602ca84012500604ca82012500c8a6042018a00c64a820018e00c62a840018e00ca8642000e600ca84260019000ca86402018c00ca86204018c⟩)
     (.leaf ⟨1, [272, 306, 80, 96, 82, 98], 0xca8642001e700ca8642001e700ca8642001e600ca8642001e600ca8642001e600ca8642001e600ca8642001e700ca8642001e600ca8642001e600ca8642001e600ca8642001e600ca8642001e700ca8642001e700ca8642001e700ca8642001e700ca8642001e700ca8642001e700ca8642001e700ca8642001e700ca8642001e700ca8642001e7⟩))))

noncomputable def cert7_13 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [82, 99, 100, 101], 0xca86420001600ca86420001600ca86420001600a8620c4004d00ca86240002c00ca86042002c006c420a80047008c420a6004700ca86420001600ca86420002e00ca86402002e00a4c2086004300ca84620002800ca86420003200ca86402003200ca64820002800ca68420003200ca68402003200ca48620003000ca48602003000ca86420003c⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 66, 82, 100, 101], 0xca86420021600ca86420021600ca86420021700ca86420021700ca86420021700ca86420021700ca86420021700ca86420021600ca86420021600ca86420021700ca86420021700ca86420021600ca86420021600ca86420021600ca86420021600ca86420021700ca86420021600ca86420021600ca86420021600ca86420021600ca864200217⟩))
     (.leaf ⟨2, [272, 32, 48, 82, 83, 99, 100], 0x648ca2001e900ca86420011600ca86420011600ca8642001a600a86c42001ba00a86c42001ba00a8c642001a200ca86420011600ca86420011600c86a42001d000c86a42001d000a4c86200177006ca8420020300ca6842001be00ca6842001be008ca6420016b00ca86420011600ca86420011600ca86420011600ca86420011600ca864200117⟩))
    (.node
     (.leaf ⟨3, [272, 32, 83, 100, 101], 0xca86420009600ca86420009600a84c62000d500ca86420009a00a68c42000b400a68c42000b400c64a82000d500ca86420009600ac68420009a00c86a42000b400c86a42000b400ca86420010000ca8642000a200ac6842000b000ac6842000b000ac6842000a200ca8642000b000ca8642000b000ca86420009600ca86420009600ca864200097⟩)
     (.leaf ⟨1, [272, 48, 64, 80, 67, 83, 100, 101], 0xca86420019600ca86420019600ca86420019700ca86420019700ca86420019700ca86420019700ca86420019700ca86420019600ca86420019700ca86420019600ca86420019600ca86420019600ca86420019700ca86420019600ca86420019600ca86420019700ca86420019600ca86420019600ca86420019700ca86420019700ca864200197⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 48, 64, 101], 0xca86420005600ca86420007e00ca68420007e00ca48620005e00ac86420005800ac86420005800ac86420007e00ac68420007e00ac48620005e00ca86420005800ca86420005800ca86420008800ca4862000b200ca86420005600ca86420005600ca4682000b200ca86420005600ca86420005600ca8642000be00ca8642000be00ca864200057⟩)
     (.leaf ⟨2, [272, 306, 64, 82, 84, 101], 0xca86420015600a64c820021f00ac8642001ec00ac8642001ec00ac82064014a00ac82064014a00ca86420015600ca86420015600ca86420015600c8a206401f400c8a206401f400ca8642001f200ca8642001f200ca86420015600ca86420015600ca86420015700ca86420017a00ca86420017a00ca86420017a00ca86420017a00ca864200157⟩))
    (.node
     (.leaf ⟨3, [272, 306, 32, 100, 101], 0xca8642000d600ca8642000d600a8c6420016800a8c6420016800a8c2064016800a8c2064016800ca86420018100c8a6420016600c8a6420016600c8a2064016600c8a2064016600ca86420016600ca86420016600ca82064016600ca82064016600ca8642000d700ca8642000d600ca8642000d600ca8642000d600ca8642000d600ca8642000d7⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 99, 100, 101], 0xca8642001d600ca8642001d600ca8642001d600ca8642001d700ca8642001d700ca8642001d700ca8642001d700ca8642001d700ca8642001d700ca8642001d600ca8642001d600ca8642001d700ca8642001d700ca8642001d600ca8642001d600ca8642001d700ca8642001d600ca8642001d600ca8642001d600ca8642001d600ca8642001d7⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [33, 67, 83, 100, 101], 0xca86420003600ca8642000360042a80c6005700ca86420006600ca86240006600ca8604200720042c60a8005700ca86420003600ac68420006600ac68240006600ac68042007200ca864200036008c6a4200066008c6a2400066008c6a0420072006a8c4200066006a8c2400066006a8c042007200ca86420003600ca86420007000ca862400070⟩)
      (.leaf ⟨1, [272, 289, 323, 48, 80, 99], 0xca86420023700ca86420023600ca86420023600ca86420023700ca86420023700ca86420023700ca86420023700ca86420023700ca86420023600ca86420023600ca86420023600ca86420023700ca86420023600ca86420023600ca86420023600ca86420023600ca86420023600ca86420023600ca86420023700ca86420023700ca864200237⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 67, 84, 100], 0xca8642001b200ca86420013600a8420c6020900ca8462001c200a8c642001da00a8c642001da00ca86420013600c8420a6020900ac8462001c200c8a642001da00c8a642001da00ca86420013600ca8642001c800ca86420013600ca86420013600ca8642001d200ca86420013600ca86420013600ca86420013600ca86420013600ca864200137⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 67, 83, 99], 0x86420ca015300a6420c8015300ca8642000b600ca86420011200a86c420013600a86c420013600c6420a8015300ca8642000b600ac86420011200c86a420013600c86a420013600ca8642000b6008ca6420011200ca68420013600ca68420013600ca86420012600ca8642000b600ca8642000b600ca8642000b600ca8642000b600ca8642000b7⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 98, 99, 100, 101], 0xca8642001b600ca8642001b600ca8642001b600ca8642001b600ca8642001b700ca8642001b700ca8642001b700ca8642001b700ca8642001b700ca8642001b700ca8642001b700ca8642001b700ca8642001b700ca8642001b600ca8642001b600ca8642001b700ca8642001b600ca8642001b600ca8642001b600ca8642001b600ca8642001b7⟩)))
   (.node
    (.node
     (.leaf ⟨3, [272, 64, 80, 96, 100, 101], 0xca86420007600ca864200076006ca842000f6004ca862000f600ca86420007600ca86420007600ca864200077006ac842000fa004ac862000fa00ca86420007600ca8642000760068ca42000fa0048ca62000fa00ca86420007600ca8642000760064ca820013e00ca8642000fe00ca8642000fe00ca8462000fe00ca8462000fe00ca864200077⟩)
     (.leaf ⟨2, [272, 306, 32, 80, 66, 98, 101], 0xca86420017600c8a6420020e00ca86420017600ca864200176008a64c200237008a64c20023700ac86420020200c820a64018900c820a64018900ca86420017600ca86420017600ca86420017600ca86420017600ca86420021a00ca86420021a00ca86420017700ca86420017600ca86420017600ca86420017600ca86420017600ca864200177⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 83, 84, 101], 0xca8642000f600ca86420019400ca68420019400c4a862001c600ac86420019800ac86420019800ca8642000f600ca8642000f600c4a862001c800ca8642000f600ca8642000f600ca8642000f700c4a862001ca00ca8642000f600ca8642000f600c4a682001ca00ca8642000f600ca8642000f600ca8642001da00ca8642001da00ca8642000f7⟩)
     (.leaf ⟨1, [272, 306, 64, 80, 82, 98, 101], 0xca8642001f600ca8642001f700ca8642001f600ca8642001f600ca8642001f700ca8642001f700ca8642001f700ca8642001f600ca8642001f600ca8642001f600ca8642001f600ca8642001f700ca8642001f700ca8642001f600ca8642001f600ca8642001f700ca8642001f700ca8642001f700ca8642001f700ca8642001f700ca8642001f7⟩))))

noncomputable def cert7_14 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨6, [33, 67, 101], 0xca86420000e00c8a6420001e00c6a8420001e00c4a2860001e00c2a4860001e00ca08642002000a8c6420001e00a6c8420001e00a4c2860001e00a2c4860001e00ac08642002000ca86420000e008462ca0001e008264ca0001e00860ca420020006482ca0001e006284ca0001e00680ca42002000ca86420000e00420ca86002000240ca860020⟩)
      (.leaf ⟨1, [272, 306, 32, 64, 82, 98, 100, 101], 0xca86420020e00ca86420020e00ca86420020e00ca86420020e00ca86420020f00ca86420020f00ca86420020f00ca86420020e00ca86420020e00ca86420020f00ca86420020f00ca86420020f00ca86420020f00ca86420020e00ca86420020e00ca86420020f00ca86420020e00ca86420020e00ca86420020e00ca86420020e00ca86420020f⟩))
     (.leaf ⟨2, [272, 32, 48, 98, 99, 84, 101], 0xca86420010e0064ac82001e900ca86420010e00ca86420010e00a8c642001c600a8c642001c600ca86420010e00c48a620017700c68a420017700c8a642001b800c8a642001b800ca8642001a200ca8462001a200ca6482001bc00ca6482001bc00a8c6420016700ca86420010e00ca86420010e00ca86420010e00ca86420010e00ca86420010f⟩))
    (.node
     (.leaf ⟨3, [272, 48, 64, 67, 83, 100], 0xca8642000f000ca86420008e008a4c620017100c4a8620012800a68c42000fa00a68c42000fa006c4a820017100ca86420008e00a4c6820012800c86a42000fa00c86a42000fa00ca86420008e00c4a8620012a00ca86420008e00ca86420008e00a4c6820012a00ca86420008e00ca86420008e00ca86420013800ca86420013800ca86420008f⟩)
     (.leaf ⟨1, [80, 97, 50, 98, 99, 84, 100, 101], 0xca86420018e00ca86420018e00ca86420018e00ca86420018e00ca86420018e00ca86420018f00ca86420018e00ca86420018f00ca86420018f00ca86420018f00ca86420018e00ca86420018f00ca86420018f00ca86420018f00ca86420018f00ca86420018e00ca86420018f00ca86420018f00ca86420018f00ca86420018f00ca86420018f⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 48, 100, 101], 0xca86420004e00ca86420004e00ca86420005000ca84620005a00a8c6420008000a8c6420008000c64a82000cd00ca86420007800ca84620009600c8a6420007e00c8a6420007e00c8a6420007800c8a4620009600ca86420007e00ca86420007e00ca8462000a400ca86420004e00ca86420004e00ca86420005e00ca86420005e00ca86420004f⟩)
     (.leaf ⟨2, [272, 306, 80, 82, 98, 101], 0xca86420014e008ca642001f200ca86420014e00ca86420014e00a864c20023300a864c200233008ca642001f400ca86420014e00ca86420014e00ca86420014e00ca86420014e00ca20864023100ca20864023100ca8642001f600ca8642001f600ca86420014f00ca86420020600ca86420020600ca86420020600ca86420020600ca86420014f⟩))
    (.node
     (.leaf ⟨3, [272, 306, 80, 98, 101], 0xca8642000ce008ca6420015600ca8642000ce00ca8642000ce00ac82064014e00ac82064014e008ac2064015600ca86420014e00ca86420014e00ca8642000ce00ca8642000ce00ca86420015000ca86420015000ac82064015000ac82064015000ca8642000cf00ca8642000de00ca8642000de00ca8642000de00ca8642000de00ca8642000cf⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 50, 99, 84, 100], 0xca8642001cf00ca8642001ce00ca8642001ce00ca8642001cf00ca8642001cf00ca8642001cf00ca8642001ce00ca8642001cf00ca8642001cf00ca8642001cf00ca8642001cf00ca8642001cf00ca8642001cf00ca8642001ce00ca8642001ce00ca8642001ce00ca8642001ce00ca8642001ce00ca8642001ce00ca8642001ce00ca8642001cf⟩))))
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨4, [81, 82, 99, 100, 101], 0xca86420002e00ca86420002e00ca86420002e002a860c40059004a860c200590042a86c000c3006c420a80059008c420a6005900ca86420002e00ca86420002e0086c42a000c300a42c086005100ca84620006400ca82640006400ca86420006a00ca64820006400ca62840006400ca68420006a00c86a042005100ac42860006a00ac24860006a⟩)
      (.leaf ⟨1, [272, 289, 323, 80, 96, 99], 0xca86420022f00ca86420022e00ca86420022e00ca86420022e00ca86420022e00ca86420022e00ca86420022f00ca86420022f00ca86420022e00ca86420022e00ca86420022e00ca86420022f00ca86420022f00ca86420022f00ca86420022f00ca86420022f00ca86420022f00ca86420022f00ca86420022f00ca86420022f00ca86420022f⟩))
     (.leaf ⟨2, [272, 32, 48, 64, 99, 84, 100], 0x86420ca01e900ca86420012e00ca86420012e00ca8642001b800a8c642001dc00a8c642001dc00ca86420012e00ca8642001b000ca8642001be00c86a42001d800c86a42001d800ca48620017d00ca8642001c200ca86420012e00ca86420012e00ca8642001ce00ca86420012e00ca86420012e00ca86420012e00ca86420012e00ca86420012f⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 99, 100, 101], 0xca8642000ae00ca8642000ae00ca8642000ae00ca86420010c00a8c6420013600a8c64200136006c420a80151008c4a620017900ca86420011400c8a6420012c00c8a6420012c00ac48620017900c8a6420011400ca86420012c00ca86420012c00ca86420012000ca8642000ae00ca8642000ae00ca8642000ae00ca8642000ae00ca8642000af⟩)
     (.leaf ⟨1, [272, 32, 48, 50, 82, 67, 99, 101], 0xca8642001ae00ca8642001af00ca8642001ae00ca8642001af00ca8642001af00ca8642001af00ca8642001af00ca8642001af00ca8642001ae00ca8642001af00ca8642001af00ca8642001ae00ca8642001af00ca8642001af00ca8642001af00ca8642001ae00ca8642001ae00ca8642001ae00ca8642001ae00ca8642001ae00ca8642001af⟩)))
   (.node
    (.node
     (.leaf ⟨3, [48, 65, 98, 83, 100, 101], 0xca86420006e00ca86420006e0028a40c600c700ca86420006e0060a84c200c10028a64c001470040c62a800c500ca86420006e00820c6a400bb0040c68a2013d00824c6a000b5004ca20860145006a0c28400b100ca86420006e00a4c6280012f0082ca064013500c4a8062012d00ca86420006e006a0c842012300ca4608200e800ca486200115⟩)
     (.leaf ⟨2, [272, 306, 32, 66, 82, 98], 0x864ca20021d00a64c820021d00ca86420016e00ca86420016e00ca86420020400ca86420020400c64a820021d00ca86420016e00ca86420016e00ac86420020400ac86420020400ca86420016e00ca86420016e008ca64200204008ca6420020400ca86420016f00ca86420016e00ca86420016e00ca86420016e00ca86420016e00ca86420016f⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 83, 99, 84, 100], 0x864ca2001e700ca8642000ee00ca8642000ee00ca4862001a600a86c420019600a86c420019600ca8642000ee00ca8642000ee00ac4862001a600c86a420019600c86a420019600ca48620016300ca4862001a800ca8642000ee00ca8642000ee00ca4682001a800ca8642000ee00ca8642000ee00ca8642001b000ca8642001b000ca8642000ef⟩)
     (.leaf ⟨1, [272, 306, 64, 66, 84, 100, 101], 0xca8642001ee00ca8642001ee00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ee00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ee00ca8642001ee00ca8642001ee00ca8642001ee00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ef00ca8642001ef⟩))))

noncomputable def cert7_15 : BT :=
  .node
  (.node
   (.node
    (.node
     (.node
      (.leaf ⟨5, [33, 83, 100, 101], 0xca86420001e00ca86420001e0042a80c6005700ca48620003200ca28640003200ca80642003c0042c60a8005700ca86420001e00ac46820003200ac26840003200ac60842003c00ca86420003600c8a4620003400c8a2640003400ca86042003e00a6c4820003400a6c2840003400ac68042003e00ca86420001e00ca48620003800ca286400038⟩)
      (.leaf ⟨1, [272, 306, 340, 32, 98, 100], 0xca86420021e00ca86420021e00ca86420021e00ca86420021e00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021f00ca86420021e00ca86420021e00ca86420021e00ca86420021e00ca86420021f⟩))
     (.leaf ⟨2, [272, 32, 48, 50, 100, 101], 0xca86420011e00ca86420011e00ca86420012000ca84620012000a8c642001cc00a8c642001cc0064c20a801eb00ca86420012200ca84620012200c8a6420014000c8a6420014000c8a6420012200c8a4620012200ca86420014000ca86420014000ca86420011e00ca86420011e00ca86420011e00ca86420011e00ca86420011e00ca86420011f⟩))
    (.node
     (.leaf ⟨3, [272, 32, 82, 99, 100, 101], 0xca86420009e00ca86420009e00ca86420009e00a86c420016f00a86c420011200a86c4200112006c4a820015f008c4a620015f00ca86420009e00c86a420012000c86a420012000ac48620015500ca86420010600ca68420011400ca68420011400ca68420010600ca86420011400ca86420011400ca86420009e00ca86420009e00ca86420009f⟩)
     (.leaf ⟨1, [272, 32, 50, 66, 82, 99, 100, 101], 0xca86420019e00ca86420019e00ca86420019e00ca86420019f00ca86420019f00ca86420019f00ca86420019f00ca86420019f00ca86420019e00ca86420019f00ca86420019f00ca86420019f00ca86420019e00ca86420019f00ca86420019f00ca86420019e00ca86420019f00ca86420019f00ca86420019e00ca86420019e00ca86420019f⟩)))
   (.node
    (.node
     (.leaf ⟨4, [272, 32, 48, 100, 101], 0xca86420005e00ca86420005e00ca8642000ae00ca8462000ae00a8c642000c200a8c642000c20064c20a800d500ca8642000b000ca8462000b000c8a642000c000c8a642000c000c8a642000b000c8a462000b000ca8642000c000ca8642000c000ca8642000d700ca86420005e00ca86420005e00ca86420005e00ca86420005e00ca86420005f⟩)
     (.leaf ⟨2, [272, 306, 64, 66, 82, 101], 0xca86420015e00ca8642001f0008a20c64022f008a20c64022f00ac8642001f800ac8642001f800ca8642001f200ca86420015e00ca86420015e00ca8642001fc00ca8642001fc00ca86420015e00ca86420015e00ca86420015e00ca86420015e00ca86420015f00ca86420021400ca86420021400ca86420021400ca86420021400ca86420015f⟩))
    (.node
     (.leaf ⟨3, [272, 306, 32, 80, 98, 101], 0xca8642000de008ca6420017a00ca8642000de00ca8642000de00a864c20018700a864c200187008ac2064017a00c820a64018700c820a64018700ca8642000de00ca8642000de00ca86420017600ca86420017600ac82064017600ac82064017600ca8642000df00ca8642000de00ca8642000de00ca8642000de00ca8642000de00ca8642000df⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 80, 82, 83, 100], 0xca8642001df00ca8642001de00ca8642001df00ca8642001df00ca8642001df00ca8642001df00ca8642001df00ca8642001de00ca8642001de00ca8642001de00ca8642001de00ca8642001df00ca8642001df00ca8642001de00ca8642001de00ca8642001df00ca8642001de00ca8642001de00ca8642001de00ca8642001de00ca8642001df⟩))))
  (.node
   (.node
    (.node
     (.leaf ⟨4, [16, 66, 83, 100, 101], 0xca86420003e00ca86420003e002048ac600b300206a8c400b30064a80c200c50064a82c000c50020c64a800bf00ca86420003e00ac48620007200ac28604006e00ac08624006e008c6a420007200ca86420003e008c2a406006e008c0a426006e00c20a86400b9008c4a06200b1008c4a26000b100ac6804200b100ac6824000b100ca86420003e⟩)
     (.leaf ⟨2, [272, 32, 48, 64, 66, 67, 101], 0xca86420013e00ca8642001c600ca6842001d000ca4862001d000a8c642001de00a8c642001de00ac8642001c600ac6842001d000ac4862001d000c8a642001de00c8a642001de00ca86420013e00ca86420013e00ca86420013e00ca86420013e00ca86420013f00ca86420013e00ca86420013e00ca86420013e00ca86420013e00ca86420013f⟩))
    (.node
     (.leaf ⟨3, [272, 32, 48, 64, 101], 0xca8642000be00ca8642000c000ca6842000c000ca4862000c000ac8642000c600ac8642000c600ac8642000c000ac6842000c000ac4862000c000ca8642000c600ca8642000c600ca86420013200ca84620013200ca8642000be00ca8642000be00ca64820013200ca8642000be00ca8642000be00ca8642000be00ca8642000be00ca8642000bf⟩)
     (.leaf ⟨1, [272, 32, 48, 64, 82, 99, 84, 100], 0xca8642001bf00ca8642001be00ca8642001be00ca8642001bf00ca8642001bf00ca8642001bf00ca8642001be00ca8642001bf00ca8642001be00ca8642001bf00ca8642001bf00ca8642001bf00ca8642001bf00ca8642001be00ca8642001be00ca8642001bf00ca8642001be00ca8642001be00ca8642001be00ca8642001be00ca8642001bf⟩)))
   (.node
    (.node
     (.leaf ⟨3, [272, 48, 64, 100, 101], 0xca86420007e00ca86420007e00ca86420008200ca4862000ae00ac86420009200ac86420009200c64a820017300ca86420008600ac4862000b000ca86420009000ca86420009000ca86420008a00ca4862000b400ca86420007e00ca86420007e00ca4862000ba00ca86420007e00ca86420007e00ca8642000c000ca8642000c000ca86420007f⟩)
     (.leaf ⟨2, [272, 306, 32, 64, 66, 101], 0xca86420017e00ca86420021000ac86420021400ac86420021400ac82064021400ac82064021400ac86420021000ca86420021400ca86420021400ca82064021400ca82064021400ca86420017e00ca86420017e00ca86420017e00ca86420017e00ca86420017f00ca86420017e00ca86420017e00ca86420017e00ca86420017e00ca86420017f⟩))
    (.node
     (.leaf ⟨2, [272, 48, 64, 80, 96, 100, 101], 0xca8642000fe00ca8642000fe00ca864200198004ca862001da00ca8642000fe00ca8642000fe00ca8642000ff008c420a60207004ac862001dc00ca8642000fe00ca8642000fe00ac4208602070048ca62001dc00ca8642000fe00ca8642000fe004c6a82001de00ca8642000fe00ca8642000fe00ca8642001e400ca8642001e400ca8642000ff⟩)
     (.leaf ⟨1, [272, 306, 32, 82, 98, 101], 0xca8642001fe00ca8642001ff00ca8642001fe00ca8642001fe00ca8642001ff00ca8642001ff00ca8642001ff00ca8642001fe00ca8642001fe00ca8642001ff00ca8642001ff00ca8642001ff00ca8642001ff00ca8642001ff00ca8642001ff00ca8642001ff00ca8642001fe00ca8642001fe00ca8642001fe00ca8642001fe00ca8642001ff⟩))))


noncomputable def cert7 : BT :=
  .node
  (.node
   (.node
    (.node
     (cert7_0)
     (cert7_1))
    (.node
     (cert7_2)
     (cert7_3)))
   (.node
    (.node
     (cert7_4)
     (cert7_5))
    (.node
     (cert7_6)
     (cert7_7))))
  (.node
   (.node
    (.node
     (cert7_8)
     (cert7_9))
    (.node
     (cert7_10)
     (cert7_11)))
   (.node
    (.node
     (cert7_12)
     (cert7_13))
    (.node
     (cert7_14)
     (cert7_15))))

theorem cert7_0_ok : cert7_0.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_1_ok : cert7_1.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_2_ok : cert7_2.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_3_ok : cert7_3.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_4_ok : cert7_4.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_5_ok : cert7_5.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_6_ok : cert7_6.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_7_ok : cert7_7.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_8_ok : cert7_8.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_9_ok : cert7_9.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_10_ok : cert7_10.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_11_ok : cert7_11.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_12_ok : cert7_12.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_13_ok : cert7_13.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_14_ok : cert7_14.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel

theorem cert7_15_ok : cert7_15.all (entryOK (n := 7) tab7 cert7) = true := by
  decide +kernel


theorem cert7_ok : cert7.all (entryOK (n := 7) tab7 cert7) = true :=
  BT.all_node
  (BT.all_node
   (BT.all_node
    (BT.all_node
     (cert7_0_ok)
     (cert7_1_ok))
    (BT.all_node
     (cert7_2_ok)
     (cert7_3_ok)))
   (BT.all_node
    (BT.all_node
     (cert7_4_ok)
     (cert7_5_ok))
    (BT.all_node
     (cert7_6_ok)
     (cert7_7_ok))))
  (BT.all_node
   (BT.all_node
    (BT.all_node
     (cert7_8_ok)
     (cert7_9_ok))
    (BT.all_node
     (cert7_10_ok)
     (cert7_11_ok)))
   (BT.all_node
    (BT.all_node
     (cert7_12_ok)
     (cert7_13_ok))
    (BT.all_node
     (cert7_14_ok)
     (cert7_15_ok))))

theorem np7_0 : npMask 7 0 = tab7.np.getD 0 0 := by decide +kernel

theorem np7_1 : npMask 7 1 = tab7.np.getD 1 0 := by decide +kernel

theorem np7_2 : npMask 7 2 = tab7.np.getD 2 0 := by decide +kernel

theorem np7_3 : npMask 7 3 = tab7.np.getD 3 0 := by decide +kernel

theorem np7_4 : npMask 7 4 = tab7.np.getD 4 0 := by decide +kernel

theorem np7_5 : npMask 7 5 = tab7.np.getD 5 0 := by decide +kernel

theorem np7_6 : npMask 7 6 = tab7.np.getD 6 0 := by decide +kernel

theorem q7_eq : (mkTab 7).q = tab7.q := by decide +kernel

theorem full7_eq : (mkTab 7).full = tab7.full := by decide +kernel

theorem tab7_eq : mkTab 7 = tab7 :=
  tab_eq_of 7 tab7 q7_eq
    (np_eq_of 7 _ rfl (fun a ha => by
      interval_cases a
      · exact np7_0
      · exact np7_1
      · exact np7_2
      · exact np7_3
      · exact np7_4
      · exact np7_5
      · exact np7_6))
    full7_eq

theorem tree7_ok : checkT tab7 (tree7.toTree 7) tab7.full = true := by decide +kernel

theorem tree7_depth : (tree7.toTree 7).depth = 9 := by decide +kernel

theorem cert7_bound : 9 ≤ (cert7.get 0).bound := by decide +kernel

theorem L3_seven : L3 7 = 9 :=
  L3_eq 7 tab7 tab7_eq tree7 cert7 9 tree7_ok tree7_depth cert7_ok cert7_bound


-- CLAIM: partial
/-- For `2 ≤ n ≤ 7` the three-colour plurality problem needs exactly `⌊5n/3⌋ - 2` questions. -/
theorem L3_small (n : ℕ) (h2 : 2 ≤ n) (hn : n ≤ 7) : L3 n = 5 * n / 3 - 2 := by
  interval_cases n
  · exact L3_two
  · exact L3_three
  · exact L3_four
  · exact L3_five
  · exact L3_six
  · exact L3_seven

end PluralityThree
