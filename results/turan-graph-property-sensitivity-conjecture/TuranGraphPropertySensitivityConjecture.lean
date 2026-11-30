import Mathlib

set_option autoImplicit false

/-!
# Turán's graph-property sensitivity conjecture for `n ≤ 7`

Source: Turán, *The critical complexity of graph properties*, IPL 18 (1984); stated as an open
conjecture in Karpas, *Lower bounds for sensitivity of graph properties*, arXiv:1609.05320.

A *graph property* on `n` vertices is a Boolean function of the `n (n - 1) / 2` possible edges
that takes the same value on isomorphic graphs; it is *nontrivial* when it is not constant.  The
*sensitivity* of `f` at a graph `G` is the number of vertex pairs whose flip (add the edge when
absent, delete it when present) changes `f`; the sensitivity of `f` is the maximum over all `G`.
Turán's conjecture: every nontrivial graph property on `n` vertices has sensitivity at least
`n - 1`.  Monotonicity is NOT assumed anywhere in this file.

## What is proved (all of it is PARTIAL: small cases only, the conjecture stays open)

* `turan_six`, `turan_seven`: the conjecture for `n = 6` and `n = 7`.
* `turan_le_seven`: the conjecture for every `n ≤ 7` (`n ≤ 5` was already known to Turán; it is
  re-proved here with the same checker).

Nothing is proved for `n ≥ 8`, and no general lower bound is proved.

## Method

A graph property is a 2-colouring of the isomorphism classes (156 classes for `n = 6`, 1044 for
`n = 7`).  The certificate lists a representative of every class, the class of each single-pair
flip of each representative together with an explicit vertex permutation witnessing it, and a
refutation tree showing that no non-constant colouring has at most `n - 2` sensitive pairs at
every class.  Everything is checked by the kernel (`decide +kernel`).
-/

namespace TuranSensitivity

/-! ## Statement-level definitions -/

/-- Flip the (potential) edge `e` of `G`: remove it when present, add it when absent. -/
def flip {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (symmDiff G.edgeSet {e})

/-- A Boolean function on graphs with vertex set `V` is a graph property when it takes the same
value on isomorphic graphs. -/
def IsGraphProperty {V : Type*} (f : SimpleGraph V → Bool) : Prop :=
  ∀ G H : SimpleGraph V, Nonempty (G ≃g H) → f G = f H

/-- The sensitivity of `f` at `G`: the number of vertex pairs whose flip changes the value. -/
def sensitivityAt {V : Type*} [Fintype V] [DecidableEq V] (f : SimpleGraph V → Bool)
    (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun e : Sym2 V => ¬ e.IsDiag ∧ f (flip G e) ≠ f G).card

/-- The sensitivity of `f`: the maximum over all graphs `G` of the sensitivity at `G`. -/
def sensitivity {V : Type*} [Fintype V] [DecidableEq V] (f : SimpleGraph V → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

theorem flip_adj {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (x y : V) :
    (flip G e).Adj x y ↔ x ≠ y ∧ ¬ (G.Adj x y ↔ s(x, y) = e) := by
  unfold flip
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
    Set.mem_singleton_iff]
  tauto

theorem le_sensitivity {V : Type*} [Fintype V] [DecidableEq V] (f : SimpleGraph V → Bool)
    (G : SimpleGraph V) : sensitivityAt f G ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ G)

/-! ## Sanity tests for the definitions -/

section Tests
open Classical

/-- Flipping an absent pair adds the edge. -/
example : (flip (⊥ : SimpleGraph (Fin 3)) s(0, 1)).Adj 0 1 := by
  rw [flip_adj]; simp

/-- Flipping a present pair deletes the edge and leaves the other edges alone. -/
example : ¬ (flip (⊤ : SimpleGraph (Fin 3)) s(0, 1)).Adj 0 1 ∧
    (flip (⊤ : SimpleGraph (Fin 3)) s(0, 1)).Adj 0 2 := by
  rw [flip_adj, flip_adj]
  refine ⟨by simp, by decide, ?_⟩
  simp only [SimpleGraph.top_adj]
  decide

/-- A constant function has sensitivity `0`. -/
example (G : SimpleGraph (Fin 4)) : sensitivityAt (fun _ => true) G = 0 := by
  simp [sensitivityAt]

example : sensitivity (fun _ : SimpleGraph (Fin 4) => true) = 0 := by
  simp [sensitivity, sensitivityAt]

/-- "The graph has no edge" is a graph property. -/
example : IsGraphProperty (fun G : SimpleGraph (Fin 3) => decide (G = ⊥)) := by
  have key : ∀ G H : SimpleGraph (Fin 3), Nonempty (G ≃g H) → G = ⊥ → H = ⊥ := by
    rintro G H ⟨φ⟩ rfl
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro h
    exact (φ.symm.map_adj_iff.mpr (by simpa using h))
  intro G H h
  have h' : Nonempty (H ≃g G) := h.map SimpleGraph.Iso.symm
  simp only [decide_eq_decide]
  exact ⟨key G H h, key H G h'⟩

/-- "The graph has no edge" has sensitivity `3 = n (n - 1) / 2` at the empty graph on 3 vertices:
every one of the three pairs is sensitive (and loops `s(a, a)` are not counted). -/
example : sensitivityAt (fun G : SimpleGraph (Fin 3) => decide (G = ⊥)) ⊥ = 3 := by
  have h : ∀ e : Sym2 (Fin 3), ¬ e.IsDiag → flip (⊥ : SimpleGraph (Fin 3)) e ≠ ⊥ := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro hd hbot
      have hab : a ≠ b := by simpa using hd
      have : (flip (⊥ : SimpleGraph (Fin 3)) s(a, b)).Adj a b := by
        rw [flip_adj]; simp [hab]
      rw [hbot] at this
      exact this
  have e : (Finset.univ.filter fun e : Sym2 (Fin 3) => ¬ e.IsDiag ∧
      decide (flip (⊥ : SimpleGraph (Fin 3)) e = ⊥) ≠ decide ((⊥ : SimpleGraph (Fin 3)) = ⊥)) =
      Finset.univ.filter fun e : Sym2 (Fin 3) => ¬ e.IsDiag := by
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, by simp [h x hx]⟩
  unfold sensitivityAt
  rw [e]
  decide

/-- "0 and 1 are adjacent" is NOT a graph property: it depends on the labelling. -/
example : ¬ IsGraphProperty (fun G : SimpleGraph (Fin 3) => decide (G.Adj 0 1)) := by
  intro h
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
  have := h G (G.map (Equiv.swap (1 : Fin 3) 2).toEmbedding)
    ⟨SimpleGraph.Iso.map (Equiv.swap (1 : Fin 3) 2) G⟩
  have h1 : G.Adj 0 1 := by simp [G]
  have h2 : ¬ (G.map (Equiv.swap (1 : Fin 3) 2).toEmbedding).Adj 0 1 := by
    simp only [SimpleGraph.map_adj, G, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    decide
  simp only [h1, decide_true] at this
  exact h2 (by simpa using this.symm)

end Tests

/-- An isomorphism transports flips. -/
def flipIso {V : Type*} {G H : SimpleGraph V} (φ : G ≃g H) (a b : V) :
    flip G s(a, b) ≃g flip H s(φ a, φ b) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro x y
    show (flip H s(φ a, φ b)).Adj (φ x) (φ y) ↔ (flip G s(a, b)).Adj x y
    rw [flip_adj, flip_adj, φ.map_rel_iff]
    have h1 : φ x ≠ φ y ↔ x ≠ y := φ.injective.ne_iff
    have h2 : s(φ x, φ y) = s(φ a, φ b) ↔ s(x, y) = s(a, b) := by
      simp only [Sym2.eq_iff, φ.injective.eq_iff]
    rw [h1, h2]

/-! ## Encoding graphs on `Fin n` as bit masks -/

/-- Index of the pair `{a, b}` (colexicographic). -/
def code (a b : ℕ) : ℕ := if a < b then b * (b - 1) / 2 + a else a * (a - 1) / 2 + b

theorem code_comm (a b : ℕ) (h : a ≠ b) : code a b = code b a := by
  unfold code
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    rw [if_pos h1, if_neg h2]
  · have h2 : b < a := by omega
    rw [if_neg h1, if_pos h2]

/-- The graph on `Fin n` whose edges are the pairs whose code is a set bit of `m`. -/
def mkG (n m : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ m.testBit (code a b) = true
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rw [code_comm _ _ (fun e => h.1 (Fin.ext e.symm))]
    exact h.2⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

theorem mkG_adj (n m : ℕ) (a b : Fin n) :
    (mkG n m).Adj a b ↔ a ≠ b ∧ m.testBit (code a b) = true := Iff.rfl

/-- All pairs `(a, b)` with `a < b < n`. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun b => (List.range b).map fun a => (a, b)

theorem mem_pairs {n a b : ℕ} : (a, b) ∈ pairs n ↔ a < b ∧ b < n := by
  unfold pairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl, rfl⟩
    exact ⟨hy, hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨b, h2, a, h1, rfl, rfl⟩

/-- Image of vertex `a` under the permutation packed in `p` (4 bits per vertex). -/
def pi (n p a : ℕ) : ℕ := (p >>> (4 * a)) % 16 % n

/-- `p` encodes an injective map sending the edges of mask `m` exactly onto those of `m'`. -/
def permCheck (n m m' p : ℕ) : Bool :=
  (pairs n).all fun ab =>
    (pi n p ab.1 != pi n p ab.2) &&
      (m'.testBit (code (pi n p ab.1) (pi n p ab.2)) == m.testBit (code ab.1 ab.2))

theorem iso_of_permCheck {n m m' p : ℕ} (hn : 0 < n) (h : permCheck n m m' p = true) :
    Nonempty (mkG n m ≃g mkG n m') := by
  have key : ∀ a b : ℕ, a < b → b < n → pi n p a ≠ pi n p b ∧
      m'.testBit (code (pi n p a) (pi n p b)) = m.testBit (code a b) := by
    intro a b hab hb
    have := (List.all_eq_true.mp h) (a, b) (mem_pairs.mpr ⟨hab, hb⟩)
    simpa using this
  have key2 : ∀ a b : Fin n, a ≠ b → pi n p a ≠ pi n p b ∧
      m'.testBit (code (pi n p a) (pi n p b)) = m.testBit (code a b) := by
    intro a b hab
    have hv : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
    · exact key a b hlt b.2
    · have := key b a hgt a.2
      refine ⟨fun e => this.1 e.symm, ?_⟩
      rw [code_comm _ _ (fun e => this.1 e.symm), code_comm _ _ hv]
      exact this.2
  let πF : Fin n → Fin n := fun a => ⟨pi n p a, Nat.mod_lt _ hn⟩
  have inj : Function.Injective πF := by
    intro a b hab
    by_contra hne
    exact (key2 a b hne).1 (congrArg Fin.val hab)
  let e : Fin n ≃ Fin n := Equiv.ofBijective πF (Finite.injective_iff_bijective.mp inj)
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  show (mkG n m').Adj (πF a) (πF b) ↔ (mkG n m).Adj a b
  rw [mkG_adj, mkG_adj]
  constructor
  · rintro ⟨hne, hb⟩
    have hab : a ≠ b := fun h => hne (by rw [h])
    exact ⟨hab, by rw [← (key2 a b hab).2]; exact hb⟩
  · rintro ⟨hab, hb⟩
    refine ⟨fun h => hab (inj h), ?_⟩
    show m'.testBit (code (pi n p a) (pi n p b)) = true
    rw [(key2 a b hab).2]; exact hb

/-- The pair code is injective on unordered pairs of `Fin n` (checked by `decide` per `n`). -/
def CodeInj (n : ℕ) : Prop :=
  ∀ x y a b : Fin n, x ≠ y → a ≠ b → code x y = code a b → (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem flip_mkG {n : ℕ} (hcode : CodeInj n) (m : ℕ) (a b : Fin n) (hab : a ≠ b) :
    flip (mkG n m) s(a, b) = mkG n (m ^^^ 2 ^ code a b) := by
  ext x y
  rw [flip_adj, mkG_adj, mkG_adj, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hxy : x = y
  · simp [hxy]
  · have hs : s(x, y) = s(a, b) ↔ code a b = code x y := by
      constructor
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact code_comm _ _ (fun e => hxy (Fin.ext e).symm)
      · intro h
        rcases hcode x y a b hxy hab h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    rw [hs]
    by_cases hc : code (a : ℕ) b = code (x : ℕ) y <;> cases hm : m.testBit (code (x : ℕ) y) <;>
      simp [hxy, hc]

/-! ## Certificate data and its checker -/

/-- Packed tables: class representatives, class of each single-edge flip of a representative,
and a permutation witnessing each of those isomorphisms. -/
structure Data where
  n : ℕ
  E : ℕ
  C : ℕ
  k : ℕ
  repTab : ℕ
  nbTab : ℕ
  permTab : ℕ

namespace Data

variable (d : Data)

def rep (c : ℕ) : ℕ := (d.repTab >>> (32 * c)) % 2 ^ 32
def nb (c t : ℕ) : ℕ := (d.nbTab >>> (16 * (c * d.E + t))) % 2 ^ 16
def perm (c t : ℕ) : ℕ := (d.permTab >>> (32 * (c * d.E + t))) % 2 ^ 32

/-- Every single-edge flip of representative `c` is isomorphic to the recorded representative. -/
def isoCheck (c : ℕ) : Bool :=
  (pairs d.n).all fun p =>
    decide (d.nb c (code p.1 p.2) < d.C) &&
      permCheck d.n (d.rep c ^^^ 2 ^ code p.1 p.2) (d.rep (d.nb c (code p.1 p.2)))
        (d.perm c (code p.1 p.2))

def isoRange (lo len : ℕ) : Bool := (List.range len).all fun i => d.isoCheck (lo + i)

theorem isoRange_spec {lo len : ℕ} (h : d.isoRange lo len = true) (c : ℕ) (h1 : lo ≤ c)
    (h2 : c < lo + len) : d.isoCheck c = true := by
  have := (List.all_eq_true.mp h) (c - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at this

/-- Number of pairs whose flip moves representative `c` to a class with a different value. -/
def diffCount (v : ℕ → Bool) (c : ℕ) : ℕ :=
  (pairs d.n).countP fun p => v (d.nb c (code p.1 p.2)) != v c

/-- `v` is a 2-colouring of the classes in which every class has at most `k` sensitive pairs. -/
def Sat (v : ℕ → Bool) : Prop := ∀ c < d.C, d.diffCount v c ≤ d.k

/-- Refutation trees. -/
inductive Tree where
  | leaf (c : ℕ)
  | unit (c c' : ℕ) (t : Tree)
  | split (c : ℕ) (t0 t1 : Tree)

def cntO (O c : ℕ) : ℕ := (pairs d.n).countP fun p => O.testBit (d.nb c (code p.1 p.2))

def cntU (O c c' : ℕ) : ℕ :=
  (pairs d.n).countP fun p =>
    O.testBit (d.nb c (code p.1 p.2)) || (d.nb c (code p.1 p.2) == c')

/-- `T`, `F`: bit sets of the classes currently assumed true / false. -/
def check : Tree → ℕ → ℕ → Bool
  | .leaf c, T, F =>
      decide (c < d.C) && (T.testBit c || F.testBit c) &&
        decide (d.k < d.cntO (if T.testBit c then F else T) c)
  | .unit c c' t, T, F =>
      decide (c < d.C) && (T.testBit c || F.testBit c) &&
        decide (d.k < d.cntU (if T.testBit c then F else T) c c') &&
        (if T.testBit c then check t (T ||| 2 ^ c') F else check t T (F ||| 2 ^ c'))
  | .split c t0 t1, T, F => check t0 T (F ||| 2 ^ c) && check t1 (T ||| 2 ^ c) F

def Ext (T F : ℕ) (v : ℕ → Bool) : Prop :=
  (∀ c, T.testBit c = true → v c = true) ∧ (∀ c, F.testBit c = true → v c = false)

theorem ext_setT {T F : ℕ} {v : ℕ → Bool} {c : ℕ} (h : Ext T F v) (hc : v c = true) :
    Ext (T ||| 2 ^ c) F v := by
  refine ⟨fun x hx => ?_, h.2⟩
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | rfl
  · exact h.1 x hx
  · exact hc

theorem ext_setF {T F : ℕ} {v : ℕ → Bool} {c : ℕ} (h : Ext T F v) (hc : v c = false) :
    Ext T (F ||| 2 ^ c) v := by
  refine ⟨h.1, fun x hx => ?_⟩
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | rfl
  · exact h.2 x hx
  · exact hc

theorem ext_opp {T F : ℕ} {v : ℕ → Bool} {c : ℕ} (h : Ext T F v)
    (ha : (T.testBit c || F.testBit c) = true) (x : ℕ)
    (hx : (if T.testBit c then F else T).testBit x = true) : (v x != v c) = true := by
  by_cases hT : T.testBit c = true
  · rw [if_pos hT] at hx
    rw [h.1 c hT, h.2 x hx]; rfl
  · have hF : F.testBit c = true := by
      rcases Bool.or_eq_true _ _ |>.mp ha with h1 | h1
      · exact absurd h1 hT
      · exact h1
    rw [if_neg hT] at hx
    rw [h.2 c hF, h.1 x hx]; rfl

theorem check_sound (t : Tree) : ∀ (T F : ℕ), d.check t T F = true →
    ∀ v, d.Sat v → Ext T F v → False := by
  induction t with
  | leaf c =>
    intro T F h v hs he
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, ha⟩, hk⟩ := h
    have hle : d.cntO (if T.testBit c then F else T) c ≤ d.diffCount v c := by
      unfold cntO diffCount
      exact List.countP_mono_left fun p _ hp => ext_opp he ha _ hp
    have := hs c hc
    omega
  | unit c c' t ih =>
    intro T F h v hs he
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, ha⟩, hk⟩, hr⟩ := h
    have hv : v c' = v c := by
      by_contra hne
      have hle : d.cntU (if T.testBit c then F else T) c c' ≤ d.diffCount v c := by
        unfold cntU diffCount
        refine List.countP_mono_left fun p _ hp => ?_
        rcases (Bool.or_eq_true _ _).mp hp with hp | hp
        · exact ext_opp he ha _ hp
        · rw [beq_iff_eq.mp hp]
          cases h1 : v c' <;> cases h2 : v c <;> simp_all
      have := hs c hc
      omega
    by_cases hT : T.testBit c = true
    · rw [if_pos hT] at hr
      exact ih _ _ hr v hs (ext_setT he (by rw [hv]; exact he.1 c hT))
    · have hF : F.testBit c = true := by
        rcases (Bool.or_eq_true _ _).mp ha with h1 | h1
        · exact absurd h1 hT
        · exact h1
      rw [if_neg hT] at hr
      exact ih _ _ hr v hs (ext_setF he (by rw [hv]; exact he.2 c hF))
  | split c t0 t1 ih0 ih1 =>
    intro T F h v hs he
    simp only [check, Bool.and_eq_true] at h
    cases hv : v c
    · exact ih0 _ _ h.1 v hs (ext_setF he hv)
    · exact ih1 _ _ h.2 v hs (ext_setT he hv)

/-- Process a list of steps `(c, t)`: `t` refutes "class `c` is true" given the classes in `F`
are false; then `c` joins `F`. -/
def runSteps : List (ℕ × Tree) → ℕ → Option ℕ
  | [], F => some F
  | (c, t) :: r, F => if d.check t (0 ||| 2 ^ c) F then runSteps r (F ||| 2 ^ c) else none

theorem ext_zero (v : ℕ → Bool) : Ext 0 0 v :=
  ⟨fun c h => by simp at h, fun c h => by simp at h⟩

theorem runSteps_sound (l : List (ℕ × Tree)) : ∀ (F F' : ℕ), d.runSteps l F = some F' →
    ∀ v, d.Sat v → Ext 0 F v → Ext 0 F' v := by
  induction l with
  | nil =>
    intro F F' h v _ he
    simp only [runSteps, Option.some.injEq] at h
    rw [← h]; exact he
  | cons a r ih =>
    obtain ⟨c, t⟩ := a
    intro F F' h v hs he
    simp only [runSteps] at h
    by_cases hc : d.check t (0 ||| 2 ^ c) F = true
    · rw [if_pos hc] at h
      have hv : v c = false := by
        cases hv : v c
        · rfl
        · exact (d.check_sound t _ _ hc v hs ⟨(ext_setT (ext_zero v) hv).1, he.2⟩).elim
      exact ih _ _ h v hs (ext_setF he hv)
    · rw [if_neg hc] at h
      exact absurd h (by simp)

/-- The combinatorial core: a colouring with all sensitivities `≤ k` that is false on class `0`
is false on every class. -/
def Core : Prop := ∀ v, d.Sat v → v 0 = false → ∀ c < d.C, v c = false

theorem core_of_final {Ffin : ℕ}
    (hrun : ∀ v, d.Sat v → Ext 0 (0 ||| 2 ^ 0) v → Ext 0 Ffin v)
    (hall : ((List.range d.C).all fun c => Ffin.testBit c) = true) : d.Core := by
  intro v hs h0 c hc
  have he := hrun v hs (ext_setF (ext_zero v) h0)
  exact he.2 c ((List.all_eq_true.mp hall) c (List.mem_range.mpr hc))

theorem core_const (hcore : d.Core) (v : ℕ → Bool) (hs : d.Sat v) (c : ℕ) (hc : c < d.C) :
    v c = v 0 := by
  have hs' : d.Sat (fun x => v x ^^ v 0) := by
    intro c hc
    have := hs c hc
    unfold diffCount at this ⊢
    have e : ∀ p : ℕ × ℕ, ((v (d.nb c (code p.1 p.2)) ^^ v 0) != (v c ^^ v 0)) =
        (v (d.nb c (code p.1 p.2)) != v c) := by
      intro p
      cases v (d.nb c (code p.1 p.2)) <;> cases v c <;> cases v 0 <;> rfl
    simp only [e]
    exact this
  have := hcore _ hs' (by simp) c hc
  revert this
  cases v c <;> cases v 0 <;> simp

/-! ## From the certificate to graph properties -/

/-- Everything a certificate has to provide. -/
structure Valid : Prop where
  hn : 0 < d.n
  hcode : CodeInj d.n
  hC : 0 < d.C
  hrep0 : d.rep 0 = 0
  hnodup : (pairs d.n).Nodup
  hiso : ∀ c < d.C, d.isoCheck c = true
  hcore : d.Core

variable {d}

theorem iso_step (hv : d.Valid) (c : ℕ) (hc : c < d.C) (a b : Fin d.n) (hab : (a : ℕ) < b) :
    d.nb c (code a b) < d.C ∧
      Nonempty (flip (mkG d.n (d.rep c)) s(a, b) ≃g mkG d.n (d.rep (d.nb c (code a b)))) := by
  have h := (List.all_eq_true.mp (hv.hiso c hc)) (a, b) (mem_pairs.mpr ⟨hab, b.2⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [flip_mkG hv.hcode _ a b (fun e => by rw [e] at hab; exact lt_irrefl _ hab)]
  exact iso_of_permCheck hv.hn h.2

theorem mkG_zero (n : ℕ) : mkG n 0 = ⊥ := by
  ext x y
  simp [mkG_adj]

theorem flip_diag {V : Type*} (G : SimpleGraph V) (a : V) : flip G s(a, a) = G := by
  ext x y
  rw [flip_adj]
  constructor
  · rintro ⟨hne, h⟩
    by_contra hadj
    apply h
    constructor
    · intro h'; exact absurd h' hadj
    · intro h'
      rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
  · intro hadj
    refine ⟨hadj.ne, fun h => ?_⟩
    rcases Sym2.eq_iff.mp (h.mp hadj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hadj.ne rfl

/-- Every graph on `Fin n` is isomorphic to one of the representatives. -/
theorem cover (hv : d.Valid) (H : SimpleGraph (Fin d.n)) :
    ∃ c < d.C, Nonempty (H ≃g mkG d.n (d.rep c)) := by
  classical
  have step : ∀ (H : SimpleGraph (Fin d.n)) (e : Sym2 (Fin d.n)),
      (∃ c < d.C, Nonempty (H ≃g mkG d.n (d.rep c))) →
      ∃ c < d.C, Nonempty (flip H e ≃g mkG d.n (d.rep c)) := by
    intro H e
    induction e using Sym2.ind with
    | _ a b =>
      rintro ⟨c, hc, ⟨φ⟩⟩
      by_cases hab : a = b
      · subst hab
        rw [flip_diag]
        exact ⟨c, hc, ⟨φ⟩⟩
      · have hφ : (φ a : ℕ) ≠ φ b := fun e => hab (φ.injective (Fin.ext e))
        rcases Nat.lt_or_gt_of_ne hφ with hlt | hgt
        · obtain ⟨h1, ⟨ψ⟩⟩ := iso_step hv c hc (φ a) (φ b) hlt
          exact ⟨_, h1, ⟨(flipIso φ a b).trans ψ⟩⟩
        · obtain ⟨h1, ⟨ψ⟩⟩ := iso_step hv c hc (φ b) (φ a) hgt
          refine ⟨_, h1, ⟨?_⟩⟩
          have := (flipIso φ b a).trans ψ
          rwa [Sym2.eq_swap] at this
  have all : ∀ s : Finset (Sym2 (Fin d.n)),
      ∃ c < d.C, Nonempty (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin d.n))) ≃g
        mkG d.n (d.rep c)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, hv.hC, ?_⟩
      rw [hv.hrep0, mkG_zero]
      simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty]
      exact ⟨SimpleGraph.Iso.refl⟩
    | insert e s he ih =>
      have := step _ e ih
      have heq : flip (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin d.n)))) e =
          SimpleGraph.fromEdgeSet ((insert e s : Finset _) : Set (Sym2 (Fin d.n))) := by
        ext x y
        rw [flip_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        constructor
        · rintro ⟨hne, h⟩
          refine ⟨?_, hne⟩
          by_contra hcon
          push Not at hcon
          exact h ⟨fun h' => absurd h'.1 hcon.2, fun h' => absurd h' hcon.1⟩
        · rintro ⟨h | h, hne⟩
          · refine ⟨hne, fun hiff => ?_⟩
            have := (hiff.mpr h).1
            rw [h] at this
            exact he this
          · refine ⟨hne, fun hiff => ?_⟩
            have := hiff.mp ⟨h, hne⟩
            rw [this] at h
            exact he h
      rwa [heq] at this
  have hH : H = SimpleGraph.fromEdgeSet ((H.edgeSet.toFinite.toFinset : Finset _) :
      Set (Sym2 (Fin d.n))) := by
    rw [Set.Finite.coe_toFinset, SimpleGraph.fromEdgeSet_edgeSet]
  rw [hH]
  exact all _

theorem diffCount_le (hv : d.Valid) (f : SimpleGraph (Fin d.n) → Bool) (hf : IsGraphProperty f)
    (c : ℕ) (hc : c < d.C) :
    d.diffCount (fun c => f (mkG d.n (d.rep c))) c ≤ sensitivityAt f (mkG d.n (d.rep c)) := by
  classical
  unfold Data.diffCount sensitivityAt
  set P : ℕ × ℕ → Bool := fun p =>
    f (mkG d.n (d.rep (d.nb c (code p.1 p.2)))) != f (mkG d.n (d.rep c)) with hP
  let g : ℕ × ℕ → Sym2 (Fin d.n) := fun p =>
    s(⟨p.1 % d.n, Nat.mod_lt _ hv.hn⟩, ⟨p.2 % d.n, Nat.mod_lt _ hv.hn⟩)
  have hmem : ∀ p ∈ pairs d.n, p.1 < p.2 ∧ p.2 < d.n := fun p hp => mem_pairs.mp hp
  have hinj : ∀ p ∈ (pairs d.n).filter P, ∀ q ∈ (pairs d.n).filter P, g p = g q → p = q := by
    intro p hp q hq h
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    have hp' := hmem _ (List.mem_filter.mp hp).1
    have hq' := hmem _ (List.mem_filter.mp hq).1
    simp only at hp' hq'
    simp only [g, Sym2.eq_iff, Fin.mk.injEq, Nat.mod_eq_of_lt hp'.2,
      Nat.mod_eq_of_lt hq'.2, Nat.mod_eq_of_lt (hp'.1.trans hp'.2),
      Nat.mod_eq_of_lt (hq'.1.trans hq'.2)] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · omega
  have hnd : (((pairs d.n).filter P).map g).Nodup :=
    List.Nodup.map_on hinj (hv.hnodup.filter _)
  rw [List.countP_eq_length_filter, ← List.length_map (f := g),
    ← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro e he
  rw [List.mem_toFinset, List.mem_map] at he
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := he
  obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
  have hab := hmem _ hp1
  simp only at hab
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · simp only [g, Sym2.mk_isDiag_iff, Fin.mk.injEq, Nat.mod_eq_of_lt hab.2,
      Nat.mod_eq_of_lt (hab.1.trans hab.2)]
    omega
  · have h1 : ((⟨a % d.n, Nat.mod_lt _ hv.hn⟩ : Fin d.n) : ℕ) = a :=
      Nat.mod_eq_of_lt (hab.1.trans hab.2)
    have h2 : ((⟨b % d.n, Nat.mod_lt _ hv.hn⟩ : Fin d.n) : ℕ) = b := Nat.mod_eq_of_lt hab.2
    obtain ⟨_, hiso⟩ := iso_step hv c hc ⟨a % d.n, Nat.mod_lt _ hv.hn⟩
      ⟨b % d.n, Nat.mod_lt _ hv.hn⟩ (by rw [h1, h2]; exact hab.1)
    rw [h1, h2] at hiso
    rw [hf _ _ hiso]
    simpa [hP] using hp2

/-- Main theorem for a valid certificate: every nontrivial graph property on `d.n` vertices has
sensitivity at least `d.k + 1`. -/
theorem main (hv : d.Valid) (f : SimpleGraph (Fin d.n) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : ∃ G, d.k + 1 ≤ sensitivityAt f G := by
  by_contra hcon
  push Not at hcon
  have hs : d.Sat (fun c => f (mkG d.n (d.rep c))) := by
    intro c hc
    have := diffCount_le hv f hf c hc
    have := hcon (mkG d.n (d.rep c))
    omega
  have hconst : ∀ H, f H = f (mkG d.n (d.rep 0)) := by
    intro H
    obtain ⟨c, hc, hiso⟩ := cover hv H
    rw [hf _ _ hiso]
    exact d.core_const hv.hcore _ hs c hc
  obtain ⟨G, H, hGH⟩ := hnt
  exact hGH (by rw [hconst G, hconst H])

end Data

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Certificate for n = 2 (2 isomorphism classes) -/

def d2 : Data where
  n := 2
  E := 1
  C := 2
  k := 0
  repTab := 0x100000000
  nbTab := 0x1
  permTab := 0x1000000010

theorem d2_iso0 : d2.isoRange 0 2 = true := by decide +kernel

theorem d2_iso : ∀ c < d2.C, d2.isoCheck c = true := by
  intro c hc
  have hc' : c < 2 := hc
  exact d2.isoRange_spec d2_iso0 c (by omega) (by omega)

theorem d2_run0 : d2.runSteps [
  (1, (.leaf 0))] (0 ||| 2 ^ 0) = some 0x3 := by decide +kernel

theorem d2_core : d2.Core := by
  refine d2.core_of_final (Ffin := 0x3) (fun v hs h0 => ?_) (by decide +kernel)
  have g0 := d2.runSteps_sound _ _ _ d2_run0 v hs h0
  exact g0

theorem d2_valid : d2.Valid where
  hn := by decide
  hcode := by unfold CodeInj; decide +kernel
  hC := by decide
  hrep0 := by decide +kernel
  hnodup := by decide +kernel
  hiso := d2_iso
  hcore := d2_core

/-- **Turán's conjecture for n = 2.** Every nontrivial graph property on 2 vertices
(not necessarily monotone) has sensitivity at least 1. -/
theorem turan_two (f : SimpleGraph (Fin 2) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : 1 ≤ sensitivity f := by
  obtain ⟨G, hG⟩ := Data.main d2_valid f hf hnt
  exact hG.trans (le_sensitivity f G)

/-! ## Certificate for n = 3 (4 isomorphism classes) -/

def d3 : Data where
  n := 3
  E := 3
  C := 4
  k := 1
  repTab := 0x7000000030000000100000000
  nbTab := 0x200020002000300010001000200020000000100010001
  permTab := 0x2100000020100000021000002100000021000000120000002010000021000000210000001020000012000000210

theorem d3_iso0 : d3.isoRange 0 4 = true := by decide +kernel

theorem d3_iso : ∀ c < d3.C, d3.isoCheck c = true := by
  intro c hc
  have hc' : c < 4 := hc
  exact d3.isoRange_spec d3_iso0 c (by omega) (by omega)

theorem d3_run0 : d3.runSteps [
  (1, (.leaf 0)),
  (2, (.leaf 1)),
  (3, (.leaf 3))] (0 ||| 2 ^ 0) = some 0xf := by decide +kernel

theorem d3_core : d3.Core := by
  refine d3.core_of_final (Ffin := 0xf) (fun v hs h0 => ?_) (by decide +kernel)
  have g0 := d3.runSteps_sound _ _ _ d3_run0 v hs h0
  exact g0

theorem d3_valid : d3.Valid where
  hn := by decide
  hcode := by unfold CodeInj; decide +kernel
  hC := by decide
  hrep0 := by decide +kernel
  hnodup := by decide +kernel
  hiso := d3_iso
  hcore := d3_core

/-- **Turán's conjecture for n = 3.** Every nontrivial graph property on 3 vertices
(not necessarily monotone) has sensitivity at least 2. -/
theorem turan_three (f : SimpleGraph (Fin 3) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : 2 ≤ sensitivity f := by
  obtain ⟨G, hG⟩ := Data.main d3_valid f hf hnt
  exact hG.trans (le_sensitivity f G)

/-! ## Certificate for n = 4 (11 isomorphism classes) -/

def d4 : Data where
  n := 4
  E := 6
  C := 11
  k := 2
  repTab := 0x3f0000001f0000001e0000000f0000000d0000000c0000000b00000007000000030000000100000000
  nbTab := 0x900090009000900090009000a00070007000700070008000900060006000600060009000900090003000400060006000800070002000200070005000600060001000100060006000700070002000700020002000700070007000200020002000600060004000300010001000500020002000200020000000100010001000100010001
  permTab := 0x32100000312000003102000013200000130200001032000032100000321000003201000023100000230100003210000010320000312000003102000013200000130200003210000031200000321000003210000032100000321000003120000031200000230100003201000023100000321000003210000010320000130200003102000013200000312000003210000021300000231000003210000032100000231000002130000030210000320100003210000032100000320100003021000021300000231000003210000032100000321000003120000021300000230100002310000032010000321000003210000010320000130200001320000031020000312000003210

theorem d4_iso0 : d4.isoRange 0 11 = true := by decide +kernel

theorem d4_iso : ∀ c < d4.C, d4.isoCheck c = true := by
  intro c hc
  have hc' : c < 11 := hc
  exact d4.isoRange_spec d4_iso0 c (by omega) (by omega)

theorem d4_run0 : d4.runSteps [
  (1, (.leaf 0)),
  (2, (.leaf 1)),
  (5, (.unit 5 6 (.unit 2 3 (.unit 2 4 (.unit 4 7 (.leaf 6)))))),
  (3, (.unit 2 6 (.leaf 3))),
  (4, (.unit 2 6 (.leaf 4))),
  (6, (.leaf 5)),
  (7, (.leaf 3)),
  (8, (.leaf 8)),
  (9, (.leaf 9)),
  (10, (.leaf 10))] (0 ||| 2 ^ 0) = some 0x7ff := by decide +kernel

theorem d4_core : d4.Core := by
  refine d4.core_of_final (Ffin := 0x7ff) (fun v hs h0 => ?_) (by decide +kernel)
  have g0 := d4.runSteps_sound _ _ _ d4_run0 v hs h0
  exact g0

theorem d4_valid : d4.Valid where
  hn := by decide
  hcode := by unfold CodeInj; decide +kernel
  hC := by decide
  hrep0 := by decide +kernel
  hnodup := by decide +kernel
  hiso := d4_iso
  hcore := d4_core

/-- **Turán's conjecture for n = 4.** Every nontrivial graph property on 4 vertices
(not necessarily monotone) has sensitivity at least 3. -/
theorem turan_four (f : SimpleGraph (Fin 4) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : 3 ≤ sensitivity f := by
  obtain ⟨G, hG⟩ := Data.main d4_valid f hf hnt
  exact hG.trans (le_sensitivity f G)

/-! ## Certificate for n = 5 (34 isomorphism classes) -/

def d5 : Data where
  n := 5
  E := 10
  C := 34
  k := 3
  repTab := 0x3ff000001ff000001fb000000ff000000fe000000ef000000ed000000ec000000eb000000df000000de0000007f0000007700000075000000740000005f0000005e00000057000000560000004f0000004d0000004c0000004b0000003f0000001f0000001e0000000f0000000d0000000c0000000b00000007000000030000000100000000
  nbTab := 0x200020002000200020002000200020002000200021001e001e001e001e001e001e001f001f001f0020001c001c001d001c001c001d0020001d001d00200020001600160018001c001c001c001c001d001f001f001500150017001b001b001b001b001e001f001e001200150012001e00150019001b001b001d001d001100110010001c00140014001c001a001b001b000f000f000f001b000f000f001b001b001c001c000e0014000e001c0014001c00140014001e001e00120012001e00120012001200120017001d001d00110011001d00110011001100110018001e001e001e000a001200120015001200150015001d001c001c0009001000100016001100140014001b001b00190007000d000f0015000f001500130014001400140003000c000c0014000c00140014001c001c001800090016000e0010000e00100011001b001b001700080015000d000f000d000f0012001b001500120007001500070012000d000d000f001a001400110006001400060011000c000c00100019001200120007001200120007000b000d000d00140011001000060011001000060004000e000c0013000f000f0005000f000f00050002000d000d000e000e000e0004000e000e0004000e0004000400160016001600160009000900090009000900090015001500120012000a000700070007000700080011001100110011000900060006000600060009001400100010000e000900090003000400060006000f000f000d000d000800070002000200070005000c000c000c000c000600060001000100060006000d000d000d000b0007000700020007000200020013000700070007000700070007000200020002000c00060006000400060006000400030001000100050005000200020005000200020002000200000001000100010001000100010001000100010001
  permTab := 0x43210000423100004213000042103000243100002413000024103000214300002140300021043000432100004321000043120000431020003421000034120000341020004321000043201000430210002143000042310000421300004310200024310000241300003410200043210000104320001034200042310000432100004321000043201000432100004321000043201000423100004230100043210000403210004302100042130000421030004321000034120000341020003142000031402000432100004231000034120000431200004320100034210000432100003402100043210000432100003412000031402000341200004312000041302000243100004230100034012000304210004321000043210000103240001304200042130000412030002431000031402000140230001043200034120000432100002143000024130000421300004320100024310000423100003402100043210000304210000324100032410000342100004321000043201000432100003421000034201000324100003240100043210000324100003421000043210000432010004321000034210000342010003241000032401000432100004132000043120000432100004321000043210000431200004321000041320000423100004213000041320000430210004320100043102000432100004312000043210000413200004321000043120000304120003401200043201000421030002430100043120000423100004132000043210000432100000132400003124000032140004210300024301000240310004132000020431000431200004321000032410000342100004321000043210000432100004321000043210000423100004231000043210000413200004312000043210000432100004213000043120000432100004132000042310000432100003241000034201000342010004320100043210000342100004321000042310000243010004321000032410000341020003420100043102000431200003412000043210000423100002430100043210000324100003412000034210000432100004312000043210000342100004321000043210000431200003240100034120000243100004321000043120000423100003421000032410000432100004321000032401000241300002431000043210000421300004231000034210000214300004312000043210000214300002413000024310000432100004213000042310000342100004321000032410000321400004032100043021000432010004321000043210000431200004310200041320000413020004103200040321000430210004320100043210000432100004321000043201000423100004230100043210000401320004103200043201000432100004103200043120000431020004132000041302000432100004032100034120000342100004321000043120000432100004321000043210000432100004312000031402000341200004230100043210000431200004230100043201000423100004321000043210000402130004203100042301000432100004103200041302000431020004132000043120000432100002143000024130000243100004321000042130000423100004321000043210000423100004213000040321000340210003420100034210000430210004320100043210000432100004320100043021000214300002413000024310000342100004213000042310000432100004321000043210000431200002143000024130000243010002431000042130000423010004231000043201000432100004321000010432000140320001430200014320000410320004130200041320000431020004312000043210

theorem d5_iso0 : d5.isoRange 0 34 = true := by decide +kernel

theorem d5_iso : ∀ c < d5.C, d5.isoCheck c = true := by
  intro c hc
  have hc' : c < 34 := hc
  exact d5.isoRange_spec d5_iso0 c (by omega) (by omega)

theorem d5_run0 : d5.runSteps [
  (1, (.leaf 0)),
  (2, (.leaf 1)),
  (5, (.unit 5 6 (.unit 5 12 (.leaf 2)))),
  (3, (.unit 2 6 (.unit 5 12 (.unit 12 15 (.unit 3 7 (.unit 3 19 (.unit 19 20 (.unit 7 9 (.unit 7 16 (.unit 15 17 (.unit 15 26 (.unit 26 27 (.unit 16 13 (.unit 16 18 (.unit 16 21 (.leaf 17)))))))))))))))),
  (4, (.unit 2 6 (.unit 5 12 (.unit 12 15 (.unit 4 7 (.unit 4 11 (.unit 4 13 (.leaf 6)))))))),
  (6, (.leaf 2)),
  (12, (.leaf 5)),
  (7, (.leaf 3)),
  (8, (.leaf 8)),
  (11, (.unit 4 13 (.unit 12 15 (.leaf 11)))),
  (13, (.unit 6 15 (.leaf 13))),
  (15, (.leaf 12)),
  (19, (.leaf 19)),
  (9, (.unit 7 16 (.unit 8 17 (.leaf 9)))),
  (14, (.leaf 11)),
  (16, (.unit 13 17 (.leaf 16))),
  (17, (.leaf 8)),
  (20, (.leaf 19)),
  (26, (.leaf 26)),
  (10, (.leaf 10)),
  (18, (.unit 9 21 (.leaf 14))),
  (21, (.unit 20 27 (.leaf 21))),
  (23, (.leaf 23)),
  (25, (.leaf 25)),
  (27, (.leaf 26)),
  (22, (.leaf 10)),
  (24, (.unit 23 29 (.leaf 24))),
  (28, (.leaf 25)),
  (29, (.leaf 29)),
  (30, (.leaf 30)),
  (31, (.leaf 31)),
  (32, (.leaf 32)),
  (33, (.leaf 33))] (0 ||| 2 ^ 0) = some 0x3ffffffff := by decide +kernel

theorem d5_core : d5.Core := by
  refine d5.core_of_final (Ffin := 0x3ffffffff) (fun v hs h0 => ?_) (by decide +kernel)
  have g0 := d5.runSteps_sound _ _ _ d5_run0 v hs h0
  exact g0

theorem d5_valid : d5.Valid where
  hn := by decide
  hcode := by unfold CodeInj; decide +kernel
  hC := by decide
  hrep0 := by decide +kernel
  hnodup := by decide +kernel
  hiso := d5_iso
  hcore := d5_core

/-- **Turán's conjecture for n = 5.** Every nontrivial graph property on 5 vertices
(not necessarily monotone) has sensitivity at least 4. -/
theorem turan_five (f : SimpleGraph (Fin 5) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : 4 ≤ sensitivity f := by
  obtain ⟨G, hG⟩ := Data.main d5_valid f hf hnt
  exact hG.trans (le_sensitivity f G)

/-! ## Certificate for n = 6 (156 isomorphism classes) -/

def d6 : Data where
  n := 6
  E := 15
  C := 156
  k := 4
  repTab := 0x7fff00003fff00003fdf00003fde00001fff00001ffb00001ff900001eff00001efe00001eef00001eed00001eec00001eeb00001edf00001ede00001dff00001dfb00001df900001df800000fff00000ffe00000f7f00000f7e00000f7700000f7600000f6f00000f6e00000f6d00000f6c00000f6b00000f3f00000f2f00000f2d00000f2700000f2300000f2100000dff00000dfe00000dfb00000dfa00000df900000df800000d7f00000d7d00000d7c00000d7b00000d7900000d7800000d7700000d7300000d7100000d7000000cff00000cfe00000cef00000cee00000ced00000cec00000ceb00000cea00000cdf00000cde000007ff000007bf000007b7000007b5000007b4000005ff000005fd000005fc000005fb000005bf000005bd000005bc000005bb000005b9000005b7000005b5000005b4000005b3000005b1000005b0000004ff000004fe000004f7000004f6000004f5000004f4000004ef000004ed000004ec000004eb000004df000004de000004bf000004be000004af000004ae000004ad000004ac000004ab000004aa000004a7000004a3000004a1000004a00000049f0000049e0000047f0000047700000475000004740000045f0000045e000004570000045600000455000004540000044f0000044d0000044c0000044b000003ff000001ff000001fb000000ff000000fe000000ef000000ed000000ec000000eb000000df000000de0000007f0000007700000075000000740000005f0000005e00000057000000560000004f0000004d0000004c0000004b0000003f0000001f0000001e0000000f0000000d0000000c0000000b00000007000000030000000100000000
  nbTab := 0x9a009a009a009a009a009a009a009a009a009a009a009a009a009a009a009b00970097009700970097009700970097009900990099009900990099009a00940094009600960094009400960096009a00960096009600960098009900930093009300930093009300930093009900930093009300930099009a009a008800880088008c00940094009400940094009400960096009600990099008600860087008b00920092009300920092009300970095009500960096007d00850085008a00850091009100850091009100960096008a009900970077008600860077009700860086008e00920092009200920093009800960076008400840076009600840084008d00910091009100910094009600960075007500840071009400820085008200940085008f00910091009500930070007400800070009300800074007c0092008300830092009000910091006f006f007b006f0091007b006f007b0091006f006f0091009100920092006e006e0083006e0092006e0083006e0092008300920083008300940094006700820082006700940082008200940082008200820082008d00930093006600800080006600930080008000930080008000800080008e009700970077007700770097007700770077007700770077008b008b008b009600960075007500760096007500750076007500750076008c008a008a009500950073007400740095007300740074007300740074008b008b0089008a008a007200720072008a007200720072007200720072008a008a008a009700970097005d005d0077007700860086007700860086008600860087009600960096005c005c00760076008500850076008500850085008500880096009400940058005c007100710088007d0075008200840082008400850095009200920054005b007000700087007300740081008300810083008600930093009200570057006b00700086007c0070007c008600800080008300910091008f00530053006a006f0085006d006f006d0085007f007f008400920092008e0049005b0065006e0086007c006e0086007c007e00800081008500850082003d005a0063006d0085006d006d0085006d005a007f008200910091008d004800560064006a0084007b006a0084007b007a0082007f008300830080003c00520062006900830069006900830069005200810080008200820082002f005a006100610082007a00610082007a0082007a005a0095008600860054005400540054008600860073007c007c007c007c0073009100840082004700530047005300840082006d007d007a007a007b006d0090008000800046004600460046008000800069007c00790079007c006900800080007e00450045002e0052007c007c0052007c007c007900790060007b007b007a002d0044002d0044007b007a0044007b007a007a00780044007900790079002c002c002c002c00790079002c0079007900790079002c00940094008c00580058008800670071007100670071007100750075007600930093008b00570057008700660070007000660070007000740074007700920092008b0055005700860065006e00700065006e007000770073007400910091008a0051005600850064006d006f0064006d006f00760072007500850085008a00510051007d004f006d006d004f006d006d007500750072007400740089004c004c0073004c006c006c004c006c006c00740074007300920086007700490054008600490077005400650065006b006e0070007000910085007600480051008400470075005300630064006a006d0071006f009000830074004600500083004600740050006200620069006c00700070008f0082007500430053008200430075005300610061006a0071006d006d00830081007400420050007c003b00730052004e006000690070006e006c006f006d00720039004b006d00390072004b004b004b0068006f006d006d008400840071004700470084004700710047004700470071006a006a006a00830080007000420046008000420070004600450045006e006b00690069007f007f006f00410041007b003a006d0044003a0044006d006a006a006800690069006c0038003800690038006c003800380038006c006900690069008e00770077004900490077007700490049005f00650065006500650066008d00760076004800480076007600480048005e00640064006400640067008200750071004300470075007100430047003f0067004f006100630064008000740070004200460074007000420046003e0066004c00600062006500810070007000420042007000700042004200310065004e004e00650062007f006f006f00410041006f006f0041004100300064004b004b00640063007e006e006e00400045006e006e00400045002b0065004e0065004e0060007a006d006d00370044006d006d00370044002a0064004b0064004b0061006700670067003f003f00670067003f003f0067003f003f003f003f005e006600660066003e003e00660066003e003e0066003e003e003e003e005f00880088008800880021005800580058005c00580058005c0058005c005c00870086008600860020005400540054005d00570057005b0057005b005b0085008500820082001e004f00530053005c00530053005c0056005a005a008100810081007e0016004e004e0052005b004e0052005b0052005b0059005a005a005a005a000a004d004d004d005a004d004d005a004d005a005a00860086007700770020005d0049004900540049004900540055005700570084008400760075001f005c0047004800530047004800530051005800560080008000740074001d005b004600460052004600460052004c005700570075007500750075001f00580043004300510043004300510058005100510085007d00710071001e005c003d003d005800470047004f0051005300530083007c0070006e001c005b003b003c005700450046004e005000540052007f007a006d006d0015005a003a003a005600440044004d004b005300530074007300700070001d0057003b003b005500420042004c005400500050006f006d006f006d001b00530035003a0051003a0041004b00530051004b00730073006500650018005b003b003b0054003b003b0054004c004e004e006d006d006300610012005a0037003a00530037003a0053004b004f004d00520052004e004e00090059003600360052003600360052004a004e004e007200720064006400170056003900390051003900390051004f004b004b006c006c0062006000110052003400380050003400380050004e004c004a004b004b004b004b0008004d00330033004b00330033004b004d004b004b0082007100710067001e00580058002f003d003f004300470043004700480080007000700066001d00570057002e003c003e00420046004200460049007c0070006b0065001c00570054002e003b0031003b0049004200450046007b006f006a0064001b00560053002d003a003000390048004100440047007a006a006a0061001900530053002d00370029003a0047003a004700440079006900690060001400520052002c0036002800380046003800460045006e006e00650065001c00550049002b003b002b0049003b004000420042006d006a00640063001b00510048002a003900290047003a0037004300410069006900620062001a0050004600280038002800460038003400420042006100610061006100190043004300250037002500430037004300370037006500650065005f001800490049002b00310049002b0031002b0031003e006400640064005e001700480048002a00300048002a0030002a0030003f0081005400540049001600540054001600490031003b003b003b003b003c007f005300530048001500530053001500480030003a003a003a003a003d006d0053004f0047001500510047001200430029003d003500370039003a00690052004e0046001400500045001000420028003c003400360038003b006c0046004c00420011004c0046001100420027003b00340034003b003800680044004b0041000f004b0044000f00410026003a00330033003a00390060004e004e0045001400420042000e00400024003b0034003b003400360044004d004d00440013003a003a000700370023003a0033003a0033003700500050003b003b00100050003b0010003b0010003b003b003400340034004b004b003a003a000f00410039000d0037000d00390037003500330033004a003800380036000c00380038000c0036000600340034003400340032003300330033003300050033003300050033000500330033003300330033006300470047003f0012004700470012003f003d00290029002900290030006200460046003e0011004600460011003e003c00280028002800280031007e00490049004900160049004900490016002b002b002e002b002e002e007a0048004700470015004800470047001500290029002f002a002d002d00790046004600450014004600460045001400270028002e0028002e002c00780044004400440013004400440044001300260026002d0026002d002d006100430043003f001200430043003f0012002f0025002900250029002a006000420042003e001100420042003e0011002e0024002800240028002b00450042003b003100100042003b00310010002e000e002b00240027002800440041003a0030000f0041003a0030000f002d000d002a002300260029002d003900390029000d003900390029000d002d000d0029000d00290026002c003800380028000c003800380028000c002c000c0028000c0028002700400040002b002b000e0040002b002b000e002b002b000e00220024002400370037002a0029000d0037002a0029000d002a0029000d000b002500230036003600280028000c003600280028000c00280028000c0004002400240025002500250025000b002500250025000b00250025000b0025000b000b005d005d005d005d005d0020002000200020002000200020002000200020005c005c0058005800580021001e001e001e001e001e001e001f001f001f005700570057005700550020001c001c001d001c001c001d0020001d001d005b005400540049004900200020001600160018001c001c001c001c001d00560051005100480048001f001f001500150017001b001b001b001b001e00530053004700470043001f001e001200150012001e00150019001b001b00500046004600420042001d001d001100110010001c00140014001c001a00410041004100410041001b001b000f000f000f001b000f000f001b001b00450045004500450040001c001c000e0014000e001c0014001c00140014004f004f004f003f003f001e001e00120012001e00120012001200120017004c004c004c003e003e001d001d00110011001d00110011001100110018005a003d003d003d002f001e001e001e000a0012001200150012001500150052003c003b003b002e001d001c001c00090010001000160011001400140044003a003a0037002d001b001b00190007000d000f0015000f00150013002c003600360036002c0014001400140003000c000c0014000c00140014004e003b003b0031002b001c001c001800090016000e0010000e00100011004b003900390030002a001b001b001700080015000d000f000d000f0012003a003a003500290029001b001500120007001500070012000d000d000f00380038003400280028001a001400110006001400060011000c000c0010003700370029002900250019001200120007001200120007000b000d000d0034003400280027002400140011001000060011001000060004000e000c003300330026002600230013000f000f0005000f000f00050002000d000d00240024002400240022000e000e000e0004000e000e0004000e00040004005900160016001600160016001600160016000900090009000900090009004d00150015001200120015001500120012000a00070007000700070008004a001100110011001100110011001100110009000600060006000600090036001400100010000e001400100010000e0009000900030004000600060033000f000f000d000d000f000f000d000d0008000700020002000700050032000c000c000c000c000c000c000c000c0006000600010001000600060023000d000d000d000b000d000d000d000b000700070002000700020002001300130007000700070013000700070007000700070007000200020002000c000c000600060004000c000600060004000600060004000300010001000500050005000200020005000500020002000500020002000200020000000100010001000100010001000100010001000100010001000100010001
  permTab := 0x5432100053421000532410005321400053210400354210003524100035214000352104003254100032514000325104003215400032150400321054005432100054321000542310005421300054210300453210004523100045213000452103005432100054312000543102005413200054130200541032003254100053421000532410005421300054210300354210003524100045213000452103005432100021543000215403002145300021450300543210001054320053421000532410005310420053102400354210003524100035104200351024005410320010534200105324001035420010352400543210005342100054321000543210005431200054310200543210005432100054312000543102005342100053412000534102005432100054320100543021005143200054132000532410005321400054310200543210004523100045213000543102004253100042513000534102005432100054321000543120002015430021054300532410005321400053210400543210001405320035124000351204001045320031524000315204005432010054321000210543005342100045231000542310005431200054310200453210005432100045132000451302005432100054321000543201004523100045230100543210005342100045032100542310005421300054210300453210005430210045123000451203005432100053412000534102003514200035140200543210004251300045231000542310005241300054310200354210005341200045123000451302004153200054321000415032005432100054321000534120004152300035140200532401005241300054210300354210005341200045123000251403003154200045230100415023001405320054321000543210001032540013052400532401005230410053210400354210003150420035124000250314003154200035140200205134000215430053412000543210002143500024153000532410005231400054310200354210004251300025134000451302002154300045231000415032005432100014053200104352003254100035241000532410005431200054310200354210005342100045132000451302005432100041532000415302001435200014350200543210003254100035241000532410005431200054310200354210005342100045132000451302005432100041532000415302001435200014350200543210004352100045321000543210005431200054310200543210004532100045312000453102004352100043512000435102005432100054320100543021004352100045321000543210005431200054310200543210004532100045312000453102004352100043512000435102005432100054321000543120004352100045321000543210005431200054310200543210004532100045312000453102004352100043512000435102005432010054321000543210001025430012054300543210005431200054310200210543004532100045312000453102004352100043512000435102005431020054312000543210005243100054231000543210005432100054320100543210005423100054321000543201005243100053421000534201005324100053240100543210005043210054032100543021005321400053210400543210005423100054321000543201005243100053421000534201005324100053240100543210005243100054132000543120005421300054320100543210005423100054321000543210005243100054321000543210005423100054231000543210005143200045023100452031005321400054210300453120004513200054321000251043005243100054321000543210005423100054231000543210005143020054132000543021005421300052410300543210005423100053420100543201005243010053421000543210005423100052430100543210003051240035014200543021005321400052310400354021005423100053420100251034005243010021504300543210005423100052430100543210004152300045123000543120005321400054320100354120005423100053421000543210005243100054321000534210005432100054321000543210001340520014305200143052005321400054310200354120004513200053421000251043004153200054321000215043000432510054321000543210004152300045123000543120005321400052140300354120005423100052431000543210005243100054231000534210004105320054321000543210001240530014205300143052005321400052130400354120004513200052431000251043004153200054231000215043000214530054321000543210001243500014235000143250005321400054320100354120003514200052431000451032003154200054231000415032005432100041053200043251005243100045013200451032005421300054210300453021004503210054320100543210005243100054321000543201005423100054230100251043003251400045013200451032005321400054210300354021004503210053421000543210005243100054321000543210004510320054321000251043004152300045012300451032005321400053120400354021003504120054230100543210005243100054230100543201005423100054321000251043002150430025104300451032005321400053210400354021004503210053420100534210004053210054320100543210005432100054320100132054001243500014235000143250005321400053210400354021003504210052431000415032003054210054231000451032005432100054321000032154000243510004235100043251005321400053210400354021003504210052430100524310003054210054230100542310005432010054321000032154004352100045321000543210005432100054320100543210005432100054321000543201005342100053421000534201005432100054320100543210004352100045321000543021005431200054310200543210005432100045312000453102005342100043512000435102005432100054320100543210005243100054231000543210005432100054320100532410005423100054321000543201005243100053421000534201005432100054321000543210005134200053142000543120005213400054320100532410005423100045312000543201005243100043512000534201005432100054321000543210004015320041053200543210005214300052140300532410004305210054321000543201004035210053421000534201005432010054321000543210002015430021054300543210005214300052140300210543004305210054321000543201004035210053421000534201005432010054321000543210004352100045312000453120005431200054320100543210004532100054321000453021005342100035412000543210005432100054321000453120004352100045312000453120005431200054320100542310004523100054320100453012005342100035412000534201005432100054321000543210004352100045213000453021005421300054310200542310004523100054320100453012005342100035412000435102005432100045312000543210004352100045213000453120005421300054320100542310004523100054321000453021005342100035412000543210005432100054321000453120004015320045213000453120005312400054320100532410003514200054321000453021004035210035412000543210005432100054321000543210002105430012045300453120005312400052140300210543003514200054321000251043004035210004325100543210005432100045312000543210004351020045312000354021005431200053410200543210004532100053420100354012004352010034502100543210005432100053420100354021004351020045213000354021005421300053410200542310004523100053420100354012004352010034502100543210005432100054321000453120004251030045213000354021005421300052410300532410003514200053420100354012003154020034502100543210005342010054321000543210001024350012045300354021005312400051320400210543003514200053420100153024003154020013504200543210004351020045312000543210004352100045231000453210005432100054320100542310005432100045321000453201005432100054321000543201005423100054230100543210004352100045231000453210005432100054320100542310005432100045321000453201005432100054321000543201005423100054230100543210004351200045231000354210005432100054320100542310005342100045321000453201004352100054321000435021005432100054321000543210004351200045231000345120005341200054320100542310004351200035412000453201004352100054321000435021005432100054321000543210004351200035240100354210005432100054230100532401005342100045321000452301003254100054230100435012004305210054321000543210004351200035240100354210005432100054230100532401005342100045321000452301003254100054230100435012004305210054321000543210004351200035241000354210005432100054320100532410005342100045321000453201003254100054231000435021005432100043052100543210001043520034152000345120005132400054320100431520004351200015324000453201003254100054231000435021005432100043052100543210003254100035241000354210005432100054320100532410005342100045321000453201005432100043521000435201004325100043250100543210003254100035241000354210005432100054320100532410005342100045321000453201005432100043521000435201004325100043250100543210005143200054132000543120005432100054321000543210005423100054213000543210005243100052413000534210005214300053241000532140005143200054032100543021005432010054210300543210005423100054213000543210005243100052413000543210005214300054231000542130005043210054032100543021005432010053210400543210005423100054213000534210005243100052413000543210005214300054321000543120005043210054032100543021005432010053210400543210005423100054213000524310005243100052413000542310005214300054321000543210000143250004132500043125000432150053210400543210005423100054213000514320005243100052413000541320005214300054312000543210005143200054132000543120005432100054321000543210005432100054312000543210005342100053412000534210005432100054321000543120005143200054132000543120005432010054320100532410005423100054312000543210005243100053412000534210005214300054321000543210005024310052043100543021005432010051032400521430005423100054213000543210005243100052413000534210005214300054312000543210005124300052143000543120005432100054321000521430005423100054213000543210005243100052413000534210005432100052143000521340005143200054132000543021005432010054310200543210005432100054312000543210005342100053412000543210005432100054321000543120005143200054032100453012005432010054210300542310004523010054312000543210005342100053412000543210005432100054321000543210005024310045210300453012004531020053021400541320004523010045203100543210005342100053412000543210005214300054312000543210005124300052143000543021005432010054310200521430005423100054213000543210005243100052413000543210005432100054321000543120005024310052043100543021005432010053120400521430005423100054213000521430005134200052413000543210005432100054321000521430002451030025410300354012003541020054310200543210004532010045302100534210004352010043502100543210005432100054321000543120002351040025310400354012003541020053210400543210004532010045302100534210004352010043502100543210005432100054321000543210000342150004321500043125000432150053210400543210004532010045302100534210004352010043502100543210005432100054312000543210005124300052143000354012003541020054310200521430005423100054213000534210005243100052413000543210005432100054321000543120005024310052043100354012003541020053210400521430004523010054213000534210004253010052413000543210005432100054321000543210000124350002143500043125000432150053210400521430003514020035104200512430003154020031504200521430005432100054312000543210005143200045231000453210005432100054321000542310005432100054321000543210005432100054321000543210005423100054231000543210005143200054132000543120005432100054321000541320005431200054213000543210005432100053412000543210005314200054231000543210005143200045231000453210005432010054320100542310005342100054321000453201005342100053412000543210005423100054321000543210005143200045231000534021005432010053410200542310005341200054312000453201005342100053412000543210005423100054321000543210005143200035240100354201005432010054320100532410005342100054321000453201003254010053412000542310005314200054321000543210005043210034150200345102005432010050321400532410005342100054321000453201003254010053412000542310005314200054321000543210004251300045231000534120005432100054321000542310005341200054312000543210005342100054321000534120005432100054321000534120005142300045231000534120005432100054321000532410005341200054312000543210005243100054231000534120005314200054321000543210005142300054132000534120005432100054321000531420005241300054213000543210005243100054231000534120005214300053412000543210005132400053142000534120005432100054321000521430005241300054213000543210005243100054231000534120005432100053142000513240003254100035241000354210005432100054321000532410005342100054321000543210005432100053421000534210005324100053241000543210003254100035241000354210005432100054321000532410005342100054321000543210005432100053421000534210005324100053241000543210005143200045230100453201004532010054320100542310005432100045321000543210005432100054321000453201005423100045230100543210005143200045130200453102004532010054210300541320005431200045213000543210005432100054321000453201005423100045230100543210004251300045230100453201004532010054320100542310005341200045312000543210005342100054321000543210005432100054321000543210004251300045230100453102004532010054310200541320005341200045213000534120005342100054321000435021005432100054321000543210004251300035140200453201004523010054130200542310005341200045312000543210005342100045230100453201005423100054321000543210004251300035140200453102004523010054120300541320005341200045213000543210005342100045230100354102005314200054321000543210005132400045230100453201004532010054320100521430005241300045213000543210005243100054231000543210005432100054231000543210004032510045230100453201004532010054320100512340005132400035214000513240005243100054231000534120005432100053142000543210004250310045230100345012003541020054310200542310004350210045312000534120004352100045320100543210005432100045320100435021004250310045230100345012003541020054310200521430005241300045213000534120004253100054231000543210005432100054321000534120004250310034051200345012003541020054210300521430005241300045213000534120003254100045230100542310004532010054321000543210001032540013052400135024001532040053210400310542003150420035214000513240003254100035140200531420003541020053412000543210003254100035240100354201004532010054320100532410005342100045321000543210005432100053421000354201005324100035240100543210003254100035240100354201004532010054320100532410005342100045321000543210005432100053421000354201005324100035240100543210005143200045132000453120004532100054321000541320005431200054321000453210005432100054312000543210005413200054231000542130004351020045132000453120004532100054321000541320005431200054321000453210005432100054312000543210005413200054321000543120005143200045132000453120004532100054321000541320005431200054321000453210005432100054312000542310005413200054321000543210005143200045132000453120004532100054321000541320005431200054321000453210005432100054312000541320005413200054312000543210003254100035241000354210004532100054321000532410005342100054321000453210005432100054321000543210005423100054231000543210003254100045132000453120004532100054321000541320005431200054321000453210005421300054312000543210005413200054231000543210003254010035241000354210003542100054321000532410005342100053421000453210005432100043521000543210005423100054321000543210003254010035241000354210003542100054321000532410005342100053421000453210005431200043512000543210005423100054321000543210003254010035241000354210002354010052430100532410005342100032540100254301005432100043521000542310004325100054321000543210003254010035241000354210002354010052430100532410005342100032540100254301005432100043521000542310004325100054321000543210003254100035241000354120003542100054321000532410005341200053421000453210005431200054321000435210005432100054321000543120003254100035241000354120002543100054321000532410005341200052431000453210005431200054231000435210004325100054321000543210003254100035241000254130002543100054321000532410005241300052431000453210005421300054231000435210003215400054312000543210002154300025143000254130002543100054321000521430005241300052431000453210005421300054231000435210005432100043251000432150005043210054032100543021005432010054321000543210005423100054213000542103005243100052413000524103005214300052140300521043005043210054032100543021005432010054321000543210005432100054312000543102005342100053412000534102005432100054320100543021005024310052043100543021005432010054321000521430005423100054213000543102005243100052413000534102005432100051043200510342005043210054032100543021005432010054321000542310005432100054321000543201005432100054321000543201005423100054230100543210005021430054032100543021005432010054321000540321005430210054213000542103005432100053412000534102005314200053140200543210005042310054032100534021005432010054321000542310005341200054312000543201005342100054321000534021005432100054321000534120005042310053041200534021005423010054321000531402005341200054312000541302005243100054230100534012005304210054321000543210005021430052041300524031005423010054321000510324005130420054213000541203005243100053140200514023005104320053412000543210005032410053042100534021005432010054321000521430005241300054213000543201005243100054231000534021005432100053042100503241005043210054032100543021005432010054321000532410005342100054321000543201005432100053421000534201005324100053240100543210005043210054032100543021005432010054321000532410005342100054321000543201005432100053421000534201005324100053240100543210005043210045132000453120004532100054321000541320005431200054321000543210005432100054312000543210005413200054231000542130005042130045132000543021005432010054321000541320005430210054320100543102005432100054312000543210005413200054321000543120005032140054032100543021005432010054321000530412005340120054320100542103005243010054312000542310005413200054321000543210005032140054032100543021005432010054321000501324005031240050321400542103005243010052403100541320005204310054312000543210005043210045132000453120004532100054321000532410005342100054321000543210005432100054321000543210005423100054231000543210005043210045132000453120004532100054321000541320005431200054321000543210005421300054312000543210005413200054231000543210004153020045132000354210005342010054321000532410005342010053420100543201005432100053421000543210005423100052430100543210004153020045132000543021005342010054321000532410005341020053420100543102005431200053412000543210005423100052430100543210004153200045132000354120003542100054321000532410005341200053421000543210005431200054321000534210005432100054321000543120003254100035241000354120003542100054321000532401005341200052431000543210005431200054231000534210005324100054321000543210004153200045132000354120003542100054321000532401005241300052431000543210005421300054231000534210005214300054312000543210002154300025143000254130002543100054321000521430005241300052431000543210005421300054231000534210005432100053241000532140005043210045032100453021004532010045321000540321005430210054320100543210005432100054312000543102005413200054130200541032005043210045032100453021004532010045321000540321005430210054320100543210005432100054321000543201005423100054230100543210005043210045013200451032004532010045321000540132005410320054320100543210005410320054312000543102005413200054130200543210004153200045032100354120003542100045321000540321005341200053421000543210005431200054321000543210005432100054321000543120003254100035140200354120004523010045321000531402005341200054230100543210005431200054230100543201005423100054321000543210003254100045021300452031004523010045321000540213005420310054230100543210005410320054130200543102005413200054312000543210002154300025143000254130002543100045321000521430005241300052431000543210005421300054231000543210005432100054231000542130004053210045032100354021003542010035421000540321005340210053420100534210005430210054320100543210005432100054320100543021002154300025143000254130002543100035421000521430005241300052431000534210005421300054231000543210005432100054321000543120002154300025143000254130002543010025431000521430005241300052430100524310005421300054230100542310005432010054321000543210001054320015043200154032001543020015432000510432005140320051430200514320005410320054130200541320005431020054312000543210

theorem d6_iso0 : d6.isoRange 0 100 = true := by decide +kernel

theorem d6_iso1 : d6.isoRange 100 56 = true := by decide +kernel

theorem d6_iso : ∀ c < d6.C, d6.isoCheck c = true := by
  intro c hc
  have hc' : c < 156 := hc
  by_cases h0 : c < 100
  · exact d6.isoRange_spec d6_iso0 c (by omega) (by omega)
  exact d6.isoRange_spec d6_iso1 c (by omega) (by omega)

theorem d6_run0 : d6.runSteps [
  (1, (.leaf 0)),
  (2, (.leaf 1)),
  (5, (.leaf 1)),
  (3, (.unit 2 6 (.unit 5 12 (.unit 3 7 (.unit 3 19 (.unit 12 15 (.unit 6 13 (.unit 19 20 (.unit 19 44 (.unit 19 54 (.unit 7 16 (.unit 13 17 (.unit 13 52 (.unit 15 40 (.unit 15 56 (.unit 16 18 (.unit 16 21 (.unit 16 41 (.unit 16 58 (.unit 20 27 (.unit 17 8 (.unit 17 23 (.unit 17 42 (.unit 17 48 (.unit 17 57 (.unit 17 75 (.unit 40 65 (.unit 44 68 (.unit 40 38 (.unit 40 35 (.unit 40 45 (.unit 20 25 (.unit 20 55 (.unit 52 51 (.unit 52 53 (.unit 53 59 (.unit 53 80 (.unit 27 28 (.unit 27 29 (.unit 27 66 (.unit 27 70 (.leaf 45)))))))))))))))))))))))))))))))))))))))))),
  (4, (.unit 2 6 (.unit 2 12 (.unit 4 7 (.unit 4 11 (.unit 4 13 (.leaf 6))))))),
  (6, (.leaf 2)),
  (12, (.leaf 5)),
  (50, (.unit 50 51 (.unit 12 15 (.unit 6 13 (.unit 51 52 (.unit 51 54 (.unit 51 56 (.unit 15 17 (.unit 15 20 (.unit 15 40 (.unit 52 55 (.unit 52 57 (.unit 52 58 (.unit 52 75 (.unit 17 27 (.unit 20 21 (.split 38 (.unit 56 65 (.unit 56 68 (.unit 20 19 (.unit 20 7 (.unit 20 25 (.unit 20 45 (.leaf 40))))))) (.unit 12 19 (.unit 12 35 (.unit 40 48 (.unit 40 65 (.unit 56 68 (.unit 56 104 (.unit 104 105 (.leaf 65))))))))))))))))))))))))),
  (7, (.leaf 3)),
  (8, (.unit 6 13 (.unit 6 15 (.unit 8 9 (.unit 8 17 (.unit 8 74 (.unit 74 75 (.unit 17 18 (.unit 17 21 (.unit 17 23 (.unit 17 27 (.unit 17 42 (.unit 17 48 (.unit 17 57 (.unit 9 10 (.unit 9 77 (.unit 10 22 (.unit 7 16 (.leaf 16))))))))))))))))))),
  (11, (.unit 4 13 (.unit 11 14 (.unit 11 34 (.unit 11 36 (.unit 36 41 (.unit 36 42 (.unit 36 55 (.unit 14 18 (.unit 14 25 (.unit 14 37 (.unit 37 43 (.unit 7 16 (.unit 16 15 (.unit 16 21 (.unit 16 27 (.unit 16 53 (.unit 16 58 (.unit 53 59 (.unit 18 17 (.unit 18 22 (.unit 18 9 (.unit 18 24 (.unit 18 28 (.unit 18 49 (.unit 18 78 (.unit 41 40 (.unit 41 39 (.unit 41 46 (.unit 41 66 (.unit 41 69 (.unit 58 56 (.unit 58 54 (.unit 58 52 (.unit 58 60 (.unit 58 80 (.unit 58 20 (.unit 58 70 (.unit 58 82 (.unit 58 105 (.leaf 21))))))))))))))))))))))))))))))))))))))))),
  (13, (.unit 6 15 (.unit 6 51 (.leaf 4)))),
  (15, (.unit 6 51 (.unit 12 19 (.unit 12 35 (.unit 12 38 (.unit 35 40 (.leaf 15))))))),
  (19, (.unit 19 20 (.unit 19 44 (.unit 19 54 (.unit 7 9 (.unit 7 14 (.unit 7 16 (.unit 8 17 (.unit 54 58 (.unit 20 21 (.unit 20 25 (.unit 20 27 (.unit 20 45 (.unit 20 55 (.unit 20 68 (.unit 14 18 (.unit 14 41 (.leaf 16)))))))))))))))))),
  (35, (.unit 35 36 (.unit 35 40 (.unit 35 54 (.unit 19 20 (.unit 19 44 (.unit 44 68 (.unit 54 55 (.unit 54 51 (.unit 54 58 (.unit 54 77 (.unit 20 21 (.unit 20 27 (.unit 40 41 (.unit 40 38 (.unit 40 42 (.unit 40 45 (.unit 40 48 (.unit 40 65 (.unit 20 25 (.leaf 44))))))))))))))))))))),
  (38, (.unit 38 39 (.unit 38 40 (.unit 38 44 (.unit 38 56 (.unit 15 16 (.unit 15 17 (.unit 15 20 (.unit 15 26 (.unit 15 52 (.unit 26 27 (.unit 26 65 (.leaf 40))))))))))))),
  (51, (.leaf 50)),
  (9, (.unit 7 16 (.unit 8 17 (.leaf 9)))),
  (14, (.unit 7 16 (.leaf 11))),
  (16, (.unit 7 20 (.unit 7 54 (.unit 35 40 (.leaf 16))))),
  (17, (.leaf 8)),
  (20, (.leaf 19)),
  (26, (.leaf 26)),
  (34, (.unit 11 36 (.unit 35 40 (.leaf 34)))),
  (36, (.unit 35 40 (.unit 35 54 (.leaf 36)))),
  (39, (.unit 38 40 (.unit 38 56 (.leaf 39)))),
  (40, (.leaf 35)),
  (44, (.unit 19 54 (.unit 38 56 (.leaf 44)))),
  (52, (.unit 51 54 (.unit 51 56 (.unit 51 74 (.unit 74 75 (.leaf 52)))))),
  (54, (.unit 51 56 (.leaf 54))),
  (56, (.unit 51 74 (.unit 74 75 (.leaf 56)))),
  (74, (.leaf 74)),
  (10, (.unit 9 18 (.unit 9 21 (.leaf 10)))),
  (18, (.unit 9 21 (.unit 9 77 (.unit 74 75 (.unit 14 25 (.unit 14 37 (.unit 14 41 (.unit 14 55 (.unit 37 43 (.leaf 18)))))))))),
  (21, (.unit 9 77 (.unit 74 75 (.leaf 21)))),
  (23, (.leaf 23)),
  (25, (.leaf 25)),
  (27, (.leaf 26)),
  (37, (.leaf 34)),
  (41, (.unit 36 42 (.unit 36 55 (.unit 39 45 (.unit 39 57 (.unit 44 68 (.leaf 41))))))),
  (42, (.unit 36 55 (.leaf 42))),
  (45, (.unit 39 57 (.unit 44 68 (.leaf 45)))),
  (48, (.leaf 48)),
  (53, (.leaf 53)),
  (55, (.unit 54 58 (.leaf 55))),
  (57, (.leaf 57)),
  (58, (.unit 54 68 (.unit 54 77 (.unit 74 75 (.leaf 58))))),
  (65, (.leaf 26)),
  (68, (.leaf 44)),
  (75, (.leaf 74)),
  (77, (.leaf 77)),
  (104, (.leaf 104)),
  (120, (.leaf 120)),
  (22, (.leaf 10)),
  (24, (.leaf 24)),
  (28, (.unit 25 64 (.unit 25 69 (.unit 37 43 (.leaf 28))))),
  (29, (.unit 23 62 (.unit 23 76 (.leaf 29)))),
  (43, (.leaf 37)),
  (46, (.unit 42 66 (.unit 45 70 (.leaf 46)))),
  (49, (.unit 48 70 (.leaf 49))),
  (59, (.leaf 53)),
  (60, (.unit 48 70 (.leaf 60))),
  (62, (.unit 23 76 (.unit 42 66 (.unit 48 70 (.leaf 62))))),
  (64, (.unit 25 69 (.leaf 64))),
  (66, (.unit 42 96 (.leaf 66))),
  (69, (.unit 45 70 (.leaf 69))),
  (70, (.unit 45 121 (.unit 48 98 (.leaf 70)))),
  (76, (.leaf 76)),
  (78, (.unit 77 82 (.unit 77 89 (.unit 89 90 (.leaf 78))))),
  (80, (.leaf 80)),
  (82, (.unit 77 89 (.unit 89 90 (.leaf 82)))),
  (89, (.leaf 89)),
  (96, (.leaf 96)),
  (98, (.leaf 98)),
  (105, (.leaf 104)),
  (108, (.leaf 108)),
  (121, (.leaf 120)),
  (30, (.unit 22 61 (.unit 24 63 (.unit 24 79 (.leaf 30))))),
  (31, (.leaf 31)),
  (47, (.unit 43 67 (.unit 46 71 (.leaf 47)))),
  (61, (.unit 49 71 (.unit 60 83 (.leaf 61)))),
  (63, (.unit 24 79 (.unit 43 67 (.unit 49 71 (.leaf 63))))),
  (67, (.unit 43 97 (.leaf 67))),
  (71, (.unit 46 72 (.unit 46 122 (.unit 49 99 (.leaf 71))))),
  (72, (.unit 60 83 (.unit 62 100 (.leaf 72)))),
  (79, (.leaf 79)),
  (81, (.leaf 81)),
  (83, (.unit 60 127 (.leaf 83))),
  (86, (.leaf 86)),
  (90, (.leaf 89)),
  (94, (.leaf 94)),
  (97, (.unit 96 109 (.leaf 97))),
  (99, (.unit 98 111 (.leaf 99))),
  (100, (.unit 96 109 (.unit 98 111 (.leaf 100)))),
  (106, (.leaf 106)),
  (109, (.unit 96 122 (.unit 108 111 (.unit 108 114 (.leaf 109))))),
  (111, (.unit 98 127 (.leaf 111))),
  (114, (.leaf 114)),
  (122, (.unit 121 123 (.leaf 122))),
  (123, (.leaf 123)),
  (127, (.leaf 127)),
  (32, (.unit 31 87 (.leaf 32))),
  (73, (.leaf 47)),
  (84, (.unit 61 129 (.leaf 84))),
  (85, (.unit 31 87 (.leaf 85))),
  (87, (.leaf 87)),
  (91, (.unit 90 129 (.leaf 91))),
  (95, (.unit 94 102 (.leaf 95))),
  (101, (.unit 97 110 (.unit 99 112 (.leaf 101)))),
  (102, (.leaf 94)),
  (107, (.leaf 107)),
  (110, (.unit 97 126 (.unit 126 130 (.leaf 110)))),
  (112, (.unit 99 129 (.leaf 112)))] (0 ||| 2 ^ 0) = some 0x8f05ff7fcefffffffffffffdffffffff := by decide +kernel

theorem d6_run1 : d6.runSteps [
  (115, (.unit 114 116 (.leaf 115))),
  (116, (.unit 114 137 (.unit 137 138 (.leaf 116)))),
  (124, (.unit 122 126 (.unit 122 128 (.unit 126 130 (.leaf 124))))),
  (126, (.leaf 126)),
  (128, (.unit 123 144 (.unit 144 145 (.leaf 128)))),
  (129, (.unit 127 131 (.leaf 129))),
  (131, (.leaf 131)),
  (137, (.leaf 137)),
  (144, (.leaf 144)),
  (33, (.leaf 33)),
  (88, (.unit 32 92 (.unit 85 117 (.leaf 88)))),
  (92, (.leaf 92)),
  (103, (.leaf 95)),
  (113, (.unit 107 132 (.leaf 113))),
  (117, (.leaf 117)),
  (118, (.unit 102 141 (.leaf 118))),
  (125, (.leaf 125)),
  (130, (.leaf 126)),
  (132, (.leaf 132)),
  (133, (.leaf 133)),
  (138, (.leaf 137)),
  (141, (.leaf 141)),
  (143, (.leaf 143)),
  (145, (.leaf 144)),
  (93, (.leaf 33)),
  (119, (.unit 103 142 (.leaf 119))),
  (134, (.unit 125 149 (.leaf 134))),
  (135, (.leaf 135)),
  (139, (.unit 138 149 (.leaf 139))),
  (142, (.unit 141 147 (.leaf 142))),
  (146, (.leaf 143)),
  (147, (.leaf 147)),
  (149, (.leaf 149)),
  (136, (.leaf 136)),
  (140, (.leaf 140)),
  (148, (.leaf 148)),
  (150, (.leaf 150)),
  (152, (.leaf 152)),
  (151, (.leaf 151)),
  (153, (.leaf 153)),
  (154, (.leaf 154)),
  (155, (.leaf 155))] 0x8f05ff7fcefffffffffffffdffffffff = some 0xfffffffffffffffffffffffffffffffffffffff := by decide +kernel

theorem d6_core : d6.Core := by
  refine d6.core_of_final (Ffin := 0xfffffffffffffffffffffffffffffffffffffff) (fun v hs h0 => ?_) (by decide +kernel)
  have g0 := d6.runSteps_sound _ _ _ d6_run0 v hs h0
  have g1 := d6.runSteps_sound _ _ _ d6_run1 v hs g0
  exact g1

theorem d6_valid : d6.Valid where
  hn := by decide
  hcode := by unfold CodeInj; decide +kernel
  hC := by decide
  hrep0 := by decide +kernel
  hnodup := by decide +kernel
  hiso := d6_iso
  hcore := d6_core

/-- **Turán's conjecture for n = 6.** Every nontrivial graph property on 6 vertices
(not necessarily monotone) has sensitivity at least 5. -/
-- CLAIM: partial
theorem turan_six (f : SimpleGraph (Fin 6) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : 5 ≤ sensitivity f := by
  obtain ⟨G, hG⟩ := Data.main d6_valid f hf hnt
  exact hG.trans (le_sensitivity f G)

/-! ## Certificate for n = 7 (1044 isomorphism classes) -/

def d7 : Data where
  n := 7
  E := 21
  C := 1044
  k := 5
  repTab := 0x1fffff000fffff000ffdff000ffdfb0007ffff0007ffdf0007ffde0007ffcf0007dfff0007dffb0007dff90007deff0007defe0007deef0007deed0007deec0007deeb0007dedf0007dede0007ddff0007ddfb0007ddf90007bfff0007bfdf0007bfde0007bfcf0007bfcd0007bfcc0007bfcb0003ffff0003fffb0003fff90003fff80003efff0003effe0003effb0003effa0003eff90003ef7f0003ef7d0003ef7c0003ef7b0003ef790003ef770003ef730003ef710003eeff0003eefe0003eefb0003eeef0003eeee0003eeed0003eeec0003eeeb0003eedf0003eede0003e7ff0003e7bf0003e7bd0003e7b70003e7b50003e6ff0003e6f70003e6f60003e6ef0003e6bf0003e6be0003e6af0003e6ae0003e6a70003e67f0003e67d0003e6770003e6750003e65f0003e6570003e6560003e64f0003bfff0003bffb0003bff90003bff80003bfdf0003bfde0003bfdb0003bfda0003bfd90003bfd80003bfcf0003bfcd0003bfcc0003bfcb0003afff0003affe0003afef0003afee0003afed0003afec0003afeb0003afea0003afe70003afe60003afe30003afe20003afe10003afdf0003afde0003afcf0003afce0003afcd0003afcc0003afcb0003af7f0003af770003af750003af740003af5f0003af5e0003af570003af560003af550003af540003af4f0003af4d0003af4c0003af4b00039fff00039ffb00039ff900039ff800039eff00039efe00039efb00039efa00039ef900039ef800039eef00039eed00039eec00039eeb00039ee900039ee800039edf00039ede00039edb00039eda00039dff00039dfb00039df900039df80001ffff0001fffe0001f7ff0001f7fe0001f7bf0001f7be0001f77f0001f77e0001f7770001f7760001f7750001f7740001f76f0001f76e0001f76d0001f76c0001f76b0001f3ff0001f3fe0001f37f0001f37e0001f3770001f3760001f36f0001f36d0001f36b0001f33f0001f33e0001f32f0001f32d0001f32b0001f3270001f3230001f3210001bfff0001bffe0001bfef0001bfee0001bfed0001bfec0001bfeb0001bfea0001bfe70001bfe60001bfe30001bfe20001bfe10001bfe00001bfdf0001bfde0001b7ff0001b7fe0001b7f70001b7f60001b7f50001b7f40001b7ef0001b7ee0001b7ed0001b7ec0001b7eb0001b7ea0001b7e70001b7e60001b7e50001b7e40001b7e30001b7e20001b7e10001b7df0001b7de0001b7d70001b7d60001b7cf0001b7ce0001b7bf0001b7be0001b7af0001b7ae0001b7ad0001b7ac0001b7ab0001b7aa0001b7a70001b7a60001b7a30001b7a20001b7a10001b79f0001b79e0001b78f0001b78e0001b78d0001b78c0001b77f0001b77e0001b7770001b7760001b7750001b7740001b76f0001b76e0001b76d0001b76c0001b76b0001b7670001b7650001b7630001b7610001b75f0001b75e0001b7570001b7560001b7550001b7540001b74f0001b74e0001b74d0001b74c0001b74b0001b3ff0001b3ef0001b3ed0001b3e70001b3e30001b3e10001b3df0001b3de0001b3cf0001b3ce0001b3cd0001b3cc0001b3cb0001b3c70001b3c600019fff00019ffe00019ffb00019ffa00019ff900019ff800019f7f00019f7e00019f7d00019f7c00019f7b00019f7a00019f7900019f7800019f7700019f7600019f7300019f7200019f7100019f7000019f6f00019f6e00019f6d00019f6c00019f6b00019f6a00019f6900019f6800019f3f00019f3e00019f3b00019f3a00019f3900019f3800019f2f00019f2e00019f2d00019f2c00019f2b00019f2a00019f2900019f2800019f2700019f2600019f2300019f2200019f2100019eff00019efe00019eef00019eee00019eed00019eec00019eeb00019eea00019ee700019ee600019ee300019ee200019ee100019ee000019edf00019ede00019dff00019dfe00019dfb00019dfa00019df900019df8000197ff000197fd000197fc000197fb000197f9000197f8000197bf000197bd000197bc000197bb000197b9000197b8000197b7000197b5000197b4000197b3000197b1000197b0000196ff000196fe000196fd000196fc000196fb000196fa000196f9000196f8000196f7000196f6000196f5000196f4000196f3000196f2000196f1000196f0000196ef000196ed000196ec000196eb000196e9000196e8000196df000196de000196dd000196dc000196db000196da000196bf000196be000196b7000196b6000196b3000196b2000196af000196ae000196ad000196ac000196ab000196aa000196a7000196a5000196a4000196a3000196a1000196a00001969f0001969e000196970001969600019693000196920001967f0001967700019675000196740001965f0001965e000196570001965600019655000196540001964f0001964d0001964c0001964b000195ff000195fd000195fc000195fb000195f9000195f8000195bf000195bb000195b9000195b800018fff00018ffe00018f7f00018f7e00018f7700018f7600018f6f00018f6e00018f6d00018f6c00018f6b00018f6a00018f3f00018f3e00018f2f00018f2e00018f2d00018f2c00018f2b00018f2a00018f2700018f2600018f2300018f2200018f2100018f2000018dff00018dfe00018dfb00018dfa00018df900018df800018d7f00018d7e00018d7d00018d7c00018d7b00018d7a00018d7900018d7800018d7700018d7600018d7300018d7200018d7100018d7000018d6f00018d6d00018d6c00018d6b00018d6900018d6800018cff00018cfe00018cef00018cee00018ced00018cec00018ceb00018cea00018cdf00018cde0000ffff0000fbff0000fbbf0000fbb70000fbb50000fbb40000bfff0000bff70000bff50000bff40000bfdf0000bfde0000bbff0000bbf70000bbf50000bbf40000bbdf0000bbde0000bbd70000bbd60000bbbf0000bbb70000bbb50000bbb40000bb9f0000bb9e0000bb970000bb960000bb950000bb9400009fff00009ffd00009ffc00009ffb00009ff900009ff800009fbf00009fbd00009fbc00009fbb00009fb900009fb800009fb700009fb500009fb400009fb300009fb100009fb000009eff00009efe00009ef700009ef600009ef500009ef400009eef00009eed00009eec00009eeb00009edf00009ede00009dff00009dfd00009dfc00009dfb00009df900009df800009bff00009bfd00009bfc00009bfb00009bf900009bf800009bbf00009bbd00009bbc00009bbb00009bb900009bb800009bb700009bb500009bb400009bb300009bb100009bb000009aff00009afe00009afd00009afc00009afb00009afa00009af900009af700009af600009af500009af400009af300009af200009af100009af000009aef00009aed00009aec00009aeb00009ae900009adf00009ade00009add00009adc00009abf00009abe00009ab700009ab600009ab500009ab400009aaf00009aae00009aad00009aac00009aab00009aaa00009aa700009aa500009aa400009aa300009aa100009aa000009a9f00009a9e00009a9700009a9600009a9500009a94000099ff000099fd000099fc000099fb000099f9000099f8000099bf000099bd000099bc000099bb000099b9000099b8000099b7000099b5000099b4000099b3000099b1000099b000008fff00008ffe00008fbf00008fbe00008fb700008fb600008fb500008fb400008f7f00008f7e00008f7700008f7600008f7500008f7400008f6f00008f6e00008f6d00008f6c00008f6b00008f3f00008f3e00008f3700008f3600008f3500008f3400008f2f00008f2e00008f2d00008f2c00008f2b00008f2700008f2600008f2500008f2400008f2300008f2100008dff00008dfe00008dfd00008dfc00008dfb00008dfa00008df900008df800008dbf00008dbe00008dbd00008dbc00008dbb00008dba00008db900008db800008db700008db600008db500008db400008db300008db200008db100008db000008d7f00008d7d00008d7c00008d7b00008d7900008d7800008d7700008d7500008d7400008d7300008d7100008d7000008cff00008cfe00008cf700008cf600008cf500008cf400008cef00008cee00008ced00008cec00008ceb00008cea00008cdf00008cde00008bff00008bfe00008b7f00008b7e00008b7700008b7600008b6f00008b6e00008b6d00008b6c00008b6b00008b6a00008b3f00008b3e00008b2f00008b2e00008b2d00008b2c00008b2b00008b2a00008b2700008b2600008b2300008b2200008b2100008b20000089ff000089fe000089fb000089fa000089f9000089f80000897f0000897e0000897d0000897c0000897b0000897a00008979000089780000897700008976000089730000897200008971000089700000896f0000896e0000896d0000896c0000896b0000896a00008969000089680000893f0000893b0000893900008938000088ff000088fe000088ef000088ee000088ed000088ec000088eb000088ea000088e7000088e6000088e3000088e2000088e1000088e0000088df000088de000087ff000087bf000087b7000087b5000087b4000085ff000085fd000085fc000085fb000085bf000085bd000085bc000085bb000085b9000085b7000085b5000085b4000085b3000085b1000085b0000084ff000084fe000084f7000084f6000084f5000084f4000084ef000084ed000084ec000084eb000084df000084de000084bf000084be000084b7000084b6000084b5000084b4000084af000084ae000084ad000084ac000084ab000084aa000084a7000084a5000084a4000084a3000084a1000084a00000849f0000849e00008497000084960000847f0000847700008475000084740000845f0000845e000084570000845600008455000084540000844f0000844d0000844c0000844b00007fff00003fff00003fdf00003fde00001fff00001ffb00001ff900001eff00001efe00001eef00001eed00001eec00001eeb00001edf00001ede00001dff00001dfb00001df900001df800000fff00000ffe00000f7f00000f7e00000f7700000f7600000f6f00000f6e00000f6d00000f6c00000f6b00000f3f00000f2f00000f2d00000f2700000f2300000f2100000dff00000dfe00000dfb00000dfa00000df900000df800000d7f00000d7d00000d7c00000d7b00000d7900000d7800000d7700000d7300000d7100000d7000000cff00000cfe00000cef00000cee00000ced00000cec00000ceb00000cea00000cdf00000cde000007ff000007bf000007b7000007b5000007b4000005ff000005fd000005fc000005fb000005bf000005bd000005bc000005bb000005b9000005b7000005b5000005b4000005b3000005b1000005b0000004ff000004fe000004f7000004f6000004f5000004f4000004ef000004ed000004ec000004eb000004df000004de000004bf000004be000004af000004ae000004ad000004ac000004ab000004aa000004a7000004a3000004a1000004a00000049f0000049e0000047f0000047700000475000004740000045f0000045e000004570000045600000455000004540000044f0000044d0000044c0000044b000003ff000001ff000001fb000000ff000000fe000000ef000000ed000000ec000000eb000000df000000de0000007f0000007700000075000000740000005f0000005e00000057000000560000004f0000004d0000004c0000004b0000003f0000001f0000001e0000000f0000000d0000000c0000000b00000007000000030000000100000000
  nbTab := 0x412041204120412041204120412041204120412041204120412041204120412041204120412041204120413040f040f040f040f040f040f040f040f040f040f04110411041104110411041104110411041104110412040b040b040e040e040e040b040b040e040e040e0412040e040e040e040e040e040e0410041004100411040a040a040a040a040d040a040a040a040a040d0411040a040a040d040a040a040d0411040d040d0412041203f603f603f603f603fd040b040b040b040b040b040b040b040b040e040e040e040e040e040e0411041103f203f203f503f503fc04080408040a040a04080408040a040a040f040c040c040c040c040d0410041003f103f103f103f103fb04070407040704070407040704070407040e0409040904090409040e040e040e03db03f003f003f403fa03f004060406040903f0040604060409040e040e03f403fa040904090411040f03c503f203f203f203c5040f03f203f203f20400040804080408040804080408040a040a040a0410040e03c403ed03ed03f103c4040e03ed03ed03f103ff040604060407040604060407040b04090409040d040c03c303da03ec03ec03c3040c03da03ec03ec03fe03ef0405040503ef04050405040a040a03f9040e040e03c103c103ed03ed03b7040b03e503f003f003e5040b03f003f0040204060406040604060407040d040d03c003c003e803e803b6040a03e403ec03ec03e4040a03ec03ec040104050405040504050408040c040a03b503bf03e203ec03b5040a03e203bf03ec03d6040803ea03ef03ea040803ef0403040504050409040903b403b403e103e103b3040703d503be03e703d5040703e703be03d9040603eb03eb040604040405040503b203b203d403d403b2040503d403b203d403d4040503d403b203d4040503b203b2040504050406040603b103b103d303eb03b1040603d303b103eb03d3040603b103eb03b1040603eb040603eb03eb0408040803aa03aa03ea03ea03aa040803aa03ea03ea03aa040803ea03ea040803ea03ea03ea03ea04010407040703a903a903e703e703a9040703a903e703e703a9040703e703e7040703e703e703e703e70402040b040b039503e503e503e50395040b03e503e503e5040b03e503e503e503e503e503e503ff03ff03ff040a040a039403e203e203e40394040a03e203e203e4040a03e203e203e403e203e203e4040003fe03fe04090409039303d803e103e10393040903d803e103e1040903d803e103e103d803e103e103ff03ff03f8040f040f03c503c503c503c5040f03c503c503c503c503c503c503c503c503fc03fc03fc03fc03fc03fc040e040e03c103c103c403c4040e03c103c103c403c403c103c103c403c403fd03fa03fa03fa03fa03fb040d040d03c003c003c003c0040d03c003c003c003c003c003c003c003c003fc03f903f903f903f903fc040c040c03bb03bf03bf03c3040c03bb03bf03bf03c303bb03bf03bf03c303fc03fc03f303f703f903f90409040903ba03ba03be03be040903ba03ba03be03be03ba03ba03be03be03fb03fa03c203c203fa03f803fe03fe03b903b903b903b903fe03b903b903b903b903b903b903b903b903f903f90392039203f903f903fa03fa03b803b803b803c203fa03b803b803b803c203b803b803b803c203fa03fa03c203fa03c203c2040f040f040f037d037d037d03c503c503f203f203f203c503f203f203f203f203f203f203f503f503f5040e040e040e037b037b037c03c403c403f003f003f103c403f003f003f103f003f003f103f603f403f4040c040c040c036c037a037a03c303c303ee03ef03ef03c303ee03ef03ef03ee03ef03ef03f503f503f303fa03fa03fa036b036b036b03c203c203bd03bd03bd03c203bd03bd03bd03bd03bd03bd03f403f403f4040e040b040b035b037b037b03b703b703f603db03db03c103e503ed03ed03e503ed03ed03f003f003f1040d040a040a035a0379037903b603b603f503da03da03c003e403ec03ec03e403ec03ec03ef03ef03f2040c04080408034b0377037a03b503b503f503bb03da03bf03e303ea03ec03e303ea03ec03f203ee03ef040904060406034a036a037803b403b403f403af03d803be03e003e903eb03e003e903eb03f103bd03f003f403f003f003050376037603af03af03f403af03af03bd037603e903e9037603e903e903f003f003bd040a040a040803590359037903a303b503f203d603da03b503d603f203da03e203e203e803ea03ec03ec04090407040603490358037503a203b303f103d503ba03b403d203f003d903e003e103e703e903ed03eb04050405040303480348036803a103b203ef03d003ad03b203d003ef03ad03df03df03e603b003ec03ec040604060402034503450378039f03b103f003a803d903b103a803f003d903de03de03e703ed03e903e903ef03ec03ea030403440374039d03ad03ef039d03ad03b0034403ee03d7037403d703e603ec03ea03b004070407040703570357035703a203a203ed03d503d503a203d503ed03d503d503d503ed03e703e703e7040504050401034303430356039e03a103ec03a703d403a103a703ec03d403d103d103ea03e803e603e603eb03e703e7030303420342039c039c03eb039c039c03a0034203e903cf034203cf03e903e703e703a004080408040002f603770377039103aa03f203d603d603aa03f203d603d603dd03e203e203e303e303e40407040703ff02f503750375039003a903f103d503d503a903f103d503d503dc03e103e103e003e003e503f003f003e502b103710376038b03a803f003a803d203a803f003a803d2037103de03e003e5037603e00406040603ff02f403550375038f039f03ed03d303d5039f03ed03d303d503cd03e503d803de03e003e10405040503fe02f303470373038e039e03ec03d003d4039e03ec03d003d403cb03e403b903d703df03e203ef03ef03e402b00354036f038a039d03ec03d003a7039d03ec03d003a7036603e303d7037403e203df03eb03eb03e102af034603650389039c03eb03ce039c039c03eb03ce039c036503e003ab034603e103e003ea03ea03e202ae034103740388039903ea039903d1039903ea039903d1034103e303d703e2037403d703e503e503e50253037103710385038503e503cd03cd038503e503cd03cd03e503cd03cd0371037103dc03e403e403e40252036f036f0384038403e403cb03cb038403e403cb03cb03e403cb03cb036f036f03dd040c03f203f2034b034b036c034b034b03f203f2036c03bb03d603d603da03d603d603da03bb03da03da040903f103f00349034903530332034a03ed03ed036a03af03d203d203db03d503d503d803ba03d903d9040503ec03ea03300348033f0330034803ec03ea033f03ad03a603d103da03d103d403d703ad03da03d703fe03ef03ef0347034702f20331033103e203e20363038d03d003d003da03d003d003da03b903d703d703e103e903e9032c034602ad032f032f03e003de03020387039803cf03d9039803cf03d903ab03d80372040603ed03e502f00345036a02f0034503ed03e5036a03a803db03cd03d203cd03d303d503a803d203d5040503ec03e402ee0343035102ef033003e803e20368039d03da03cb03d003cc03d003d603a703d103d4040403e703e102ed032e033d02ed032e03e703e1033d039c03d903ca03cf03ca03a503d5039c03cf03d5040303e203e202ec02ec036802ec02ec03e203e20368039903d603c903d003c903d603d0039903d003d003ec03ec03e302e8033f033f02ab034403da03d60366034403da036603d603cc03d003d003a603a603d103e703e703de02e7032a032a02a8034203d903d5033b034203d9033b03d503ca03cf03cf0398039803d203eb03e103e002e602ea033d02aa02eb03d803d50365032f03d5036103d303c803d203ce039803a503cf03e603d403d702e502a7032802a702e503d703d40328032d03d1030103d003c703d10397032d039703d003df03df03df02e402e402e402a902a903d003d0036002a903d0036003d0036003d003d003970397039703e203e203dd02e202e203630251034103d603d60366034103d603d6036603c903c903cb038303cc03cc03d503d503cd02a502e10361024f033b03d503d2033b033b03d503d2033b036103c803ca02e103cd03c803e103e103dc02e002e0034f0250032c03d503d50365032c03d503d5036503c803c803cd038203ca03ca03d403d403cb02a202df0339024e032803d403d10328032803d403d10328033903c703cc02df03cb03c703d303d303cd024d02de0361024d02de03d303cd036102de03d303cd036103cd03c603c802de036103c803d003d003cb024b02dc0339024c02a403d003cc036002a403d003cc036003cb035e03c902dc033903c703cf03cf03ca024a02a10326024a02a103cf03ca032602a103cf03ca032603ca030003c802a1032603c803c903c903c902490249035e0249024903c903c9035e024903c903c9035e03c903c9035e0249035e035e040b040b03fd035b035b035b03f6039503b703b703b7039503b703b703b703c103c103c103c403c403c4040a040a03fc03590359035a03f5039403b503b503b6039403b503b503b603bf03bf03c003c503c303c30409040903fa03530358035803f4039303af03b403b4039303af03b403b403bd03be03be03c403c403c203f903f903f703520352035203f3039203ae03ae03ae039203ae03ae03ae03bc03bc03bc03c303c303c30408040803fc034d0359035903f2039103aa03b503b5039103aa03b503b503c503bb03bb03bf03bf03c00407040703fb034c0357035703f1039003a903b303b3039003a903b303b303c403ba03ba03be03be03c10406040603fa03380355035803f0038f03a803b103b4038f03a803b103b403c403b803ba03c103bd03be0405040503f903370351035603ef038e03a703ad03b2038e03a703ad03b203c303ae03b903c003bc03bf03ef03ef03f302ff0354035403ee038d036903b003b0038d036903b003b003c303ae03ae03bf03bf03bc03be03be03c202fe0350035003bd038c035003ac03ac038c035003ac03ac03c2038c038c03be03be03bd03f003f003fa03380338035303db031f03a803a803af031f03a803a803af03c103c1036b03b803ba03ba03ec03ec03f903250337035103da031d03a603a703ad031d03a603a703ad03c003bf035203ae03bb03b903e103e103f803240324034f03d8031b03a503a503ab031b03a503a503ab03be03be02f1038c03ba03ba03bf03bf03f703100310035203bb031003a403a403ae031003a403a403ae03bf03bf035203bb03ae03ae040803f203c502f6034b034b03f202f603c5034b034b0391039103a303a303aa03b503b503b503b503b6040703f103c402f50349034903f102f503c4034903490390039003a203a203a903b403b403b403b403b7040603f003c402f40338034903ed02f003c10345034a038b038f039f03a203a803b703af03b103b303b4040503ef03c302f30336034703ec02ef03bf033f0348038a038e039d03a103a703b603ae03b003b203b5040503ec03c002ee0337034303ec02ee03c003430337038a038a039e039e03a603b503ad03ad03b503b2040403eb03be02ed0335033d03eb02ed03be033d033503890389039c039c03a503b403ac03ac03b403b3040303ea03bf02ec0334034803ea02ec03bf0334034803880388039903a103a403b503ad03b503ad03b003eb03e903bd02eb02fd034603e902eb03bd02fd034603870387036703a0039b03b403ac03b403ac03b103ef03ee03c302f20336033603da02da03bb03440344031e038d039d039d036903b503b503ad03ad03ae03be03bd03c202f1030e030e03ba02d903b8033e033e030f038c039b039b035003b403b403ac03ac03af03eb03e903be02ea0323033503d902d803ba03330342031c03870398039c033e03b303b103af03ab03ac03b203b003bc02e902d7030d03ad02d703ae02fc033c030d0386033c039a02e903b203b003ae038603ad03df03d703b902d60322032203d702d603b903220322031a031a0397039702ac03ad03ad03ad03ad0386040203e503c102c70345034503e502c703c10345034503850385039f039f03b703a803a803a803a803a9040103e403c002c60343034303e402c603c00343034303840384039e039e03b603a703a703a703a703aa03ea03e303bf02c50334033f03d6029f03bb03410344031903830399039d03b503aa036903a403a603a703e703e003be02c40323033d03d5029e03ba033b0342031703820398039c03b403a90350039b03a503a803d903d203ba02970333033b03d2029703ba033b0333031403140398039803b303a8033e033e03a803a503d403d003b902960322033903d0029603b903390322031303130397039703b203a702e902e903a703a603b103a803b8028f030a033e03a8028f03b8030a033e030a030a0396039b03b103a8033e03a8033e039b03ed03ed03b702f002f0033203ed02f003b702f0033202f002f003b70332039f039f03a2039f03a203a203ec03ec03b602ee02ee032503e802e803b502ef033002e802ef03b50330039d039d03a3039e03a103a103eb03e703b402e602ed032303e702e603b402ed032302e702e703b1032a039b039c03a2039c03a203a003e603e603b002e502e502fb03e602e503b002e502fb02e502e503b002fb039a039a03a1039a03a103a103ea03e203b502c502ec033003e202c503b502ec033002e202e203aa033103a30399039d0399039d039e03e703e103b302c402e6032e03e102c403b302e6032e02e002e003a9032403a20398039c0398039c039f03e903e003b402c302ea032303d5029d03af02eb032c02d402e103a8032f03a20367039f0398039b039c03e603df03b202c202e4032103d4029c03ad02e5032802d202df03a7032203a1033c039e0397039a039d03b003a703ae028e02e9030803a7028e03ae02e9030802d302d303a4032903a1033c039d033c039d039a03a0039c03ac028d02e302d1039c028d03ac02e302d102d102d1039b02fa03a002e3039c02e3039c039b03de03de03b102c102c1032a03d3029b03a802de032f029b02de03a8032f039f039f036703960398039803d703d103ad029502c0032803d0029303a702dc0322029a02d003a6032d039e039d033c03290399039703cf03cf03ab02940294032603ce029203a502ce0320029202ce03a50320039c039c02e302a6039803980399039903a4028c028c03290399028c03a4028c0329028c028c03a40329039903990329039903290329040003c503c502f602f602f603c503c502f602f602f6038103910391039103910391039103940394039403ff03c403c402f402f402f503c403c402f402f402f50380038f038f0390038f038f039003950393039303fe03c303c302f202f302f303c303c302f202f302f3037f038d038e038e038d038e038e03940394039203f803c203c202f102f102f103c203c202f102f102f1037e038c038c038c038c038c038c03930393039303e503c103b702c702f002f003c103b702c702f002f002b70395031f031f0385038b038b038f038f039003e403c003b602c602ee02ee03c003b602c602ee02ee02b60394031d031d0384038a038a038e038e039103e203bf03b502c502ec02ef03bf03b502c502ec02ef02b503940310031d03830388038a0391038d038e03e103be03b402c402ea02ed03be03b402c402ea02ed02b40393030e031b0382038703890390038c038f03d803bd03af02bf02eb02eb03bd03af02bf02eb02eb02b30393030e030e036203870387038f038f038c03b903bc03ae02be02e902e903bc03ae02be02e902e902b20392030c030c034e03860386038e038e038d03e303b503b502c502c502e803b503b502c502c502e8025d03910319031e03190391031e0388038a038a03e003b403b302c302c402e603b403b302c302c402e6025c03900317030f0314038f031c0387038b038903df03b203b202c202c202e403b203b202c202c202e4025b038e0313030d0313038e030d0386038a038a03de03b103b102c102c102e703b103b102c102c102e7025a038f030a031c030a038f031c038b0387038703d703b003ad02bd02c002e503b003ad02bd02c002e50259038e0308030d02f9038d031a038a0388038603ab03ac03ac02bc02bc02e303ac03ac02bc02bc02e30258038c02d5030b02d5038c030b03890387038703dd03aa03aa02b902e202e203aa03aa02b902e202e2023903910319031903910319031903830383038403dc03a903a902b802e002e003a903a902b802e002e0023803900317031703900317031703820382038503cd03a803a8028902de02e103a803a8028902de02e10237038f030a0314038f030a031403850362038203cb03a703a7028802dc02df03a703a7028802dc02df0236038e03080313038e030803130384034e038303950395039502b702b702b70395039502b702b702b7039502b702b702b702b702b702b703800380038003940394039402b502b502b60394039402b502b502b6039402b502b502b602b502b502b60381037f037f03930393039302b302b402b40393039302b302b402b4039302b302b402b402b302b402b403800380037e03920392039202b202b202b20392039202b202b202b2039202b202b202b202b202b202b2037f037f037f03f603f603f603f602150215035b035b035b037b037b035b035b037b037b035b037b037b037b037b037c03f503f503f503f502140214035a035a035a037a037a035a035a037a037a035a037a037a037a037a037d03f503f203f203f2020f0214034b034b034b037d036c035903590377037903590377037903770379037a03f403f003f003f002090213034a034a034a037c036b035803580376037803580376037803760378037b03f103f103ed03ed020e020e033203490349037b036a03490349036a037b03570375037503750375037803ef03ef03ea03ea02080208033103480348037a0369034803480369037a03560374037403740374037903f003f003e503e501f70213031f03450345037b036a03450345037b036a03550371037503710375037603ee03ee03e303e301d30212031e03440344037a036903440344037a036903540370037403700374037703ec03ec03e403e201f6020d031d03300343037903680330034303790368034703660377036f0373037403e903e903e003de01d20207031c032f034203780367032f034203780367034603400376036e0372037503e103e103e103e101f501f5031b032e032e03750365032e032e03750365031b0365037503650375037203d703d703d703d701d101d1031a032d032d0374032b032d032d0374032b031a032b0374032b0374037303e303e303e303dd017f0212031903190341037703660319034103770366034103770366036d036f03700376037603760371012902110318031803400376034003180340037603400340037603400211036e037103e003e003e003dc017e020c03170317032c037503650317032c03750365032c0375036503640371036e037403740374036f0128020603160316032b0374032b0316032b0374032b032b0374032b02060370036f037103710371037100df021103150315031503710364031503150371036403150371036403710364021103f403db03db03db02090209030503050305037b037b03530353036a036a0353036a036a036a036a036b03f303bb03bb03bb0201020102ff02ff02ff037a037a035203520369036903520369036903690369036c03ef03da03d603d601f1020802da0304030403790377033f033f036c036303510366036803660368036903bd03af03a803a801cd020002bf02fd02fd03780376033e033e036b036203500340036703400367036a03eb03d503d503d301f001f002d802d8030303750375032a033d036a0361033d0361036a03650365036703b0039d039d039901cc01cc02bd02bd02fb037403740329033c036902dd033c02dd0369032b032b036803e003d203d203cd017d020702d402d40302037503710314033b036a0361033b036a036103640365034003df03d003d003cb017c01ef02d202d202d60373036f0313032803680360032803680360035f0366032b036f03660366036600de020602cc02cc02cc036f036d031203120366035f03120366035f0366035f020603d803d803cd03cd01eb01eb024703020302036a036a03020302036a036a034f03610361036103610362038d038d0383038301c701c7023502f902f90369036902f902f903690369034e02dd02dd02dd02dd036303d003d003cc03c9017b01ea024502d003010368036602d003010368036603390363035e035f036002dd03ce03ce03c803c8017a017a024302ce02ce0365036502ce02ce0365036503260361035d035d036102a3036503650361036100dd01e9023f02ca02ca0365036402ca02ca0365036403110361035d0361035d01e903c803c803c803c601790179024102410300036103610241030003610361030003610361035d035d0248036003600360035e00dc0178023d023d02c80360035f023d02c80360035f02c80360035f035e035c0178035d035d035d035d00db00db023b023b023b035d035d023b023b035d035d023b035d035d035d035d00db03f203f203c503c5020f020f037d02f602f6034b034b02f602f6034b034b034d0359035903590359035a03f103f103c403c4020e020e037c02f502f5034a034a02f502f5034a034a034c0358035803580358035b03ed03ed03c403c1020b020e037b02f002f40345034902f002f4034503490338035b035303550357035803ec03ec03c303bf0205020d037a02ef02f30344034802ef02f3034403480337035a035203540356035903e803e803c003c0020a020a037902ee02ee0343034302ee02ee0343034303250359035103510359035603e703e703be03be02040204037802ed02ed0342034202ed02ed0342034203240358035003500358035703e203e203bf03bf01f4020d037702ec02ec0341034702ec02ec0341034703100359035103590351035403e003e003bd03bd01d0020c037602eb02eb0340034602eb02eb03400346030f0358035003580350035503da03da03c303bb02050205036c02da02f2033f033f02da02f2033f033f02ff0359035903510351035203ba03ba03c203b801fd01fd036b02d902f1033e033e02d902f1033e033e02fe0358035803500350035303d503d503be03ba01ee0204036a02d802ea033b033d02d802ea033b033d02d9035703550353034f035003a703a703bc03ae01ca01fc036902d702e9033a033c02d702e9033a033c02be035603540352034e035103cb03cb03b903b901e801e8036302d602d60339033902d602d60339033902460351035103510351034e03820382038c038c01c401c4036202d502d502db02db02d502d502db02db02340350035003500350034f03c103c103c103c1020b020b035b02c702c70338033802c702c703380338035b0338033803380338034c03c003c003c003c0020a020a035a02c602c60337033702c602c603370337035a0337033703370337034d03f003db03b703b701f70209037b02b102b1035b030502f002f0031f033203380345034903450349034a03ef03da03b503b501f10208037a02b002b0035a02ff02ef02ef031e033103370344034803440348034b03ec03da03b603b501f60205037902ab02b00359030402e802ee031d03300336033f034b03430347034803eb03d903b403b101f00203037802aa02af035802fd02e702ed031c032f0335033e034a03420346034903e103d803b403b401f501f3037502aa02aa0355030202e602e6031b032c030e033d0349033d0349034603df03d703b003b001ef01cf037402a902a9035402f802e502e5031a032b030d033c0348033c0348034703ea03d603b503aa01e502080377029f02ae0359030402e202ec031903300334034b033f03410343034403e903d203af03a801c102070376029d02ad035802fd02e102eb0318032f0333034a033e03400342034503e703d503b303a901e402040375029e02a80357030302e002e60317032e03230349033d033b0345034203e603d103ad03a701c002020374029c02a7035602fb02df02e50316032d03220348033c033a0344034303de03cd03a803a8017702070371029b029b0355030202de02de0315032c030a0345033b0345033b0340037403660369036901270206037002990299035402f802dd02dd01ff032b03090344033a0344033a034103d903d203b403a801e30203036a028302ad0353030202d402ea0314032a02fd03490345033b033d033e03ad03a603ae03a401ba01fb0369027d02ac035202f902d302e90309032902fc03480344033a033c033f03d403d003b203a701e201ed0368028202a70351030102d202e40313032802d7034703430339033f033c039c039803ac039b01b901c90367027c02a6035002cf02d102e30307032702bc0346034202db033e033d03d103cc03a703a60175020203660281029a0351030102d002dc0312032802d303430341033f0339033a0342033b0350033e012501fa034002770298035002cf02cf02db01fa0327029803420340033e02db033b03ca03c803a503a5017301e7036102800280034f030002ce02ce031103260244033d033b033d033b02db03bf03bb03b503b501f402050359029f029f034d02ff02c502c503100325034b0334033603340336033703be03ba03b303b301ee02040358029e029e034c02fe02c402c4030f0324034a0333033503330335033803b403af03b403af01f301f303490283029d033802fd029d02c3030e0323034902fd03380323030e033503b203ad03b203ad01ed01ed03480282029c033702fc029c02c2030d0322034802fc03370322030d033603b103a803b103a801df02030345026b029b033802fd029b02c1030a03230345033802fd030a0323033303ad03a603ad03a601b202020344026a029a033702fc029a02c0030903220344033702fc03090322033403da03da03a303a301f101f1037902ab02ab034b02da02ab02ab02da034b03250330033003300330033103d803d8039f039f01eb01eb037802aa02aa034a02bf02aa02aa02bf034a0324032f032f032f032f033203d903d503a2039f01e301f00375029702a8034902d802a502aa02d4034503230332032a032c032e032f03d703d0039d039901bf01ea0374029502a7034802bd02a402a902990344032203310329032b032d033003d403d4039e039e01e201e20373029602a2034302d202a2029602d2034303210330032803280330032d03cf03cf0398039801be01be0372029402a10342029102a10294029103420320032f03270327032f032e03d703cb039d039d017601ef036f02930293034702d602a402a402cc034103080330032803300328032b0372036503670367012601e9036e02910291034602bb02a302a301cb03400307032f0327032f0327032c03d103d103a1039901e101e10368028102a7033f02d0028102a702d0033f02fb0330033003280328032903980398039b039601b801b80367027902a6033e028b027902a6028b033e02fa032f032f03270327032a03cf03ca039c0398017401e00365027f0292033d02ce028002a102ca033b02d1032e032c032a03260327032d0328033c0329012401b7032b02740290033c0278027802a001b7033a0290032d032b032902a0032803c703c703970397017201720360027e027e033902c8027e027e02c803390242032803280328032802a003ba03ba03a203a201ee01ee035702970297033802d90297029702d9033803320323032303230323032403b903b9039e039e01e801e8035602960296033702be0296029602be033703310322032203220322032503ad03a703a1039d01de01ed0343026a0293033602d70281029502d303340330032502fb03080321032203ab03a5039c039801b101e7034202690292033502bc0280029402980333032f032402fa030703200323039c039c039c039c01dd01dd032e0269027f032302d1027f026902d10323032e032302d102d103230320039703970397039701b001b0032d0268027e03220290027e026802900322032d0322029002900322032103bb03bb0391039101d902010377029f029f034b02da029f029f034b02da03100319031d0319031d031e03af03af038b038b019102000376029d029d034a02bf029d029d034a02bf030f0318031c0318031c031f03ba03ba0390038f01d801fd03750297029e034902d80297029e034902d8030e0314031f0317031b031c03ad03ad038a0388019001fb03740295029c034802bd0295029c034802bd030d0309031e0316031a031d03b903b9038e038e01d701f2037302960296034702d602960296034702d6030c0313031d0313031d031a03ab03ab03870387018f01ce037202940294034602bb02940294034602bb030b0307031c0307031c031b03a803a8038b0385015b020003710289029b034502d40289029b034502d4030a031f031403150317031803440344031e0319010f01ff0370028702990344029902870299034402990309031e030901ff0316031903a703a7038a0384015a01fc036f02880293034302d202880293034302d20308031d031303120319031603420342031c0317010e01fa036e028602910342029102860291034202910307031c030701fa03180317034103410319031900da01ff036d02850285034102cc02850285034102cc0306031903120319031201ff03a603a6038a0383015901fb03660271029a033f02d00271029a033f02d002f9031d031903120313030903a503a503890382015801ec036502700292033d02ce02700292033d02ce02d5031b0317031103140307033b033b0317031400d901fa0364026f0284033b02ca026f0284033b02ca02cb031703150314031101fa033903390313031300d801e6035f026e026e033902c8026e026e033902c8023e031303120313031201e603b803b8038f038f01d601fd0355028f028f033802d9028f028f033802d9031f030a030e030a030e030f03ae03ae038a038a018e01fc0354028e028e033702be028e028e033702be031e0309030d0309030d031003ae03ae038e038d01d501f20347027d028e033602d7027d028e033602d7031d02f903100308030c030d03ac03ac03890387018d01ec0346027c028d033502bc027c028d033502bc031c02f7030f0307030b030e038c038c038c038c01d401d4031b027b027b030e02d5027b027b030e02d5031b02d5030e02d5030e030b0386038603860386018c018c031a027a027a030d02ba027a027a030d02ba031a02ba030d02ba030d030c03a403a403880383015701fb03410267028c033402d30267028c033402d30319031002f9030603080309033e033e031c0314010d01fa03400265028b033302980265028b033302980318030f02f701f90307030a039b039b03870382015601ec032c02660279032302d102660279032302d10317030e02d502cb030a0307033c033c031a0313010c01e6032b026402780322029002640278032202900316030d02ba01c803090308030a030a030a030a00d701f9031502610261030a02cb02610261030a02cb0315030a02cb030a02cb01f903ee036c034b034b01d301d3036c01d301d3034b034b02da02da02da02da02ff030403040304030402ff03e9036a0349034501c101d2036a01c101d20349034502d402d802d402d802fd030503020302030302fd03e603680343034301c001c0036801c001c00343034302d202d202d202d202fb030403010301030402fb03d703660347034101bf01bf0363016c01d1033f033f02cc02d602d002d002f8030403040301030102f903cf0361033d033b016a01be0361016a01be033d033b02ca02ce02ca02ce02cf030303020302030002cf03c7035e0339033901680168035e016801680339033902c802c802c802c802400301030103010301024003bd036b034a034a01d001d0035301cd01cd0338033802bf02bf02d902d9030502fd02fd02fd02fd02fe03bc03520337033701ca01ca035201ca01ca0337033702be02be02be02be02ff02fc02fc02fc02fc02ff03b003690348034401bd01cf033f01a901cc03360334029902bd02d302d7030402ff02f802f902fb02fc03ac033e0335033301a301c9033e01a301c903350333029802bc029802bc02fd02fe02f702f702fa02fd03a003670342034201bc01bc032a01a801a8032303230291029102d102d1030302fd02cf02cf02fd02fa039a03290322032201a201a2032901a201a203220322029002900290029002fb02fc028a028a02fc02fb03870362033e033e015501ce031401a701a7030e030a028b028b02cb02d5030202fd02cf02fd02cf02f7034603400346034001bb01bb0302011d01cb02fd02fd01cb02bb02cf02cf030202fd02fd02cf02cf02f7030d0309030d0309019d019d02f9010b01c802fc02fc01c802ba028a028a02f902fc02fc028a028a02f803e503b703b7039501f701f7035b035b025302b102b102b702c702f002f002c702f002f002f402f402f503e403b603b6039401f601f6035a035a025202b002b002b602c602ef02ef02c602ef02ef02f302f302f603e203b503b5039401f401f603590359025102ae02b002b502c502ec02ee02c502ec02ee02f602f202f303e103b403b4039301f301f503580358025002ad02af02b402c402eb02ed02c402eb02ed02f502f102f403d803af03af039301f301f303530353024702ad02ad02b302bf02ea02ea02bf02ea02ea02f402f402f103b903ae03ae039201f201f203520352024602ac02ac02b202be02e902e902be02e902e902f302f302f203d603b503a3039101e501f10359034b0251029f02ab025d029f02f602da02c502e202e802ec02ee02ef03d503b403a2038f01e301f00358034a0250029d02aa025c029e02f502d902c402e102e702eb02ed02f003d503b303a2039001e401ee03570349024f029e02a8025c029702f402d802c302e002e602ea02f002ed03d403b203a1038e01e201ed03560348024e029c02a7025b029602f302d702c202df02e502e902ef02ee03d303b1039f038f01df01f003550345024d029b02aa025a028f02f402d802c102de02e602f002ea02eb03d003b0039d038d01bd01ef03540344024c029902a90259028e02f302d702c002dd02e502ef02e902ec03d003ad039d038e01de01ed0351033f0245029a02a70259027d02f202d602bd02dc02e402ee02ec02e903a503ac039b038c01b601ec0350033e0244029802a60258027b02f102d502bc02db02e302ed02eb02ea03d203a203a2038b01e301e303490349024f029702970257029d02f002d4029d02d402f002e602e602e703d103a103a1038801e101e103480348024e029502950256029c02ef02d3029c02d302ef02e502e502e803d003a1039e038a01de01e203470343024b029302960256028e02ee02d2029502d002ec02e802e402e503cf03a0039c038701bc01e003460342024a029102940255028d02ed02d1029402cf02eb02e702e302e603ce039c039c038901dd01dd033d033d0243029202920255027c02ea02ce027c02ce02ea02e602e602e30397039a039a038601b501b5033c033c0242029002900254027a02e902cd027a02cd02e902e502e502e403cd039f039f038501db01eb03450345024d028902a50233029b02f002d4029b02f002d402de02e002e103cc039d039d038301ad01ea03440344024c028702a40231029a02ef02d3029a02ef02d302dd02df02e203cb039e039e038401da01e803430343024b028802a20232029302ee02d2029302ee02d202dc02e202df03ca039c039c038201ac01e703420342024a028602a10230029202ed02d1029202ed02d102db02e102e003c9039903990383017101ea034103410249028502a4022f028c02ec02d0028c02ec02d002e202dc02dd0361036703670362012301e903400340024801c602a3022d028b02eb02cf028b02eb02cf02e102db02de03c8039803980382016f01e7033b033b0241028402a1022e027902ea02ce027902ea02ce02e002de02db0339033c033c034e012101e6033a033a024001c302a0022c027602e902cd027602e902cd02df02dd02dc036a03af0332031f01c101c103530305024702830283019101cd02f002f002bf02d402d402d802d802d9035103ae0325031001ba01ba035202ff0246027d027d018e01ca02ef02ef02be02d302d302d702d702da036803ad0330031d01b201c003510304024502810282019001ba02ee02ec02bd02d002d202da02d602d7033d03ac0323030e01a301b9035002fd02440277027c018d01b602ed02eb02bc02cf02d102d902d502d8036503ab032c031b01b101b1034f0302023f02800280018f016b02ea02ea02bb02ce02ce02d802d802d5031303860308030c01a101a1034e02f9023e02760276018c015402e902e902ba02cd02cd02d702d702d60366039d0330031901ad01bf033f0304024502710281015301cc02e802e2029902da02cc02d002d202d3033b039b0323030a019701b8033e02fd024402650279014f01c902e702e1029802d902cb02cf02d102d40365039c032e031701ac01b1033d030302430270027f015201b902e602e0029102d802ca02ce02d402d10328039a03210308019601a2033c02fb024202640274014e01b502e502df029002d702c902cd02d302d203610398032a0314016601be033b03020241026f0280015101b802e602de028b02d802ca02d402ce02cf0301033c02fb02f9011b01b7033a02f8024001a60278014d01b402e502dd028a02d702c902d302cd02d00360039703280313016401b003390301023d026e027e0150016902e402dc027802d602c802d202d002cd02ce02e302d102d5011901a002db02cf023c01a00273014c014c02e302db027502d5023c02d102cf02ce0364032c032c031501ab01ab03020302023f026f026f00d601cb02d402d401cb02d402d402ca02ca02cb03120308030803060195019502f902f9023e0260026000d301c802d302d301c802d302d302c902c902cc035f032803280312016101aa03010301023d026d026e00d501b702d202d001b702d202d002cc02c802c902ca02d102d102cb0115019402cf02cf023c0194025f00d201b302d102cf01b302d102cf02cb023c02ca035d032603260311015f015f03000300023b026c026c00d4016702ce02ce016702ce02ce02ca02ca023c03aa03aa0391039101e501e5034d02f60239029f029f023902f6029f029f02b902c502c502c502c502c603a903a90390039001e401e4034c02f50238029e029e023802f5029e029e02b802c402c402c402c402c703a8039f038f038b01df01e3033802f40237028f0297023302f0029b029d028902c702bf02c102c302c403a7039e038e038a01de01e2033702f30236028e0296023202ef029a029c028802c602be02c002c202c5039d039d038a038a01de01de033602ee0231028e0293023102ee0293028e027102c502bd02bd02c502c2039c039c0389038901dd01dd033502ed0230028d0292023002ed0292028d027002c402bc02bc02c402c3039903990388038801dc01e1033402ec022f028c0295022f02ec028c0295026702c502bd02c502bd02c0039803980387038701af01e0033302eb022e028b0294022e02eb028b0294026602c402bc02c402bc02c103690331038d031e01bd01bd02ff02f20235027d027d018b02da0299029901c702c502c502bd02bd02be03500324038c030f01b601b602fe02f10234027b027b018802d90298029801c402c402c402bc02bc02bf0367032f0387031c01af01bc02fd02ea022d0279027c018a02d8028b029101a702c302c102bf02bb02bc033c03220386030d019f01b502fc02e9022c0276027a018702d7028a029001a102c202c002be02ba02bd032b032b031a031a01ae01ae02f802d6018902780278018902d602780278011c02bd02bd02bd02bd02ba03070307030b030b019a019a02f702d5018602750275018602d502750275010a02bc02bc02bc02bc02bb038503850385038501db01db02c702c7021f02890289021f02c70289028902c7028902890289028902b8038403840384038401da01da02c602c6021e02880288021e02c60288028802c6028802880288028802b9039103910391038101d901d902f602f60239025d025d02f60239025d025d0239025d025d02b502b502b6039003900390038001d801d802f502f50238025c025c02f50238025c025c0238025c025c02b402b402b7038f038f038f038001d601d802f402f40237025a025c02f40237025a025c0237025a025c02b702b302b4038e038e038e037f01d501d702f302f302360259025b02f302360259025b02360259025b02b602b202b5038d038d038d037f01d501d502f202f202350259025902f202350259025902350259025902b502b502b2038c038c038c037e01d401d402f102f102340258025802f102340258025802340258025802b402b402b303e3034b034b02f6017f01d3034b034b017f02f601d3025d029f029f02ab029f029f02ab02ae02b002b003e0034a034a02f5017e01d003490349017d02f401d2025c029d029e02aa029d029e02aa02ad02b102af03df0348034802f3017c01cf03480348017c02f301cf025b029c029c02a9029c029c02a902ac02b002b003de0345034502f4017701d203450345017702f401d2025a029b029b02a8029b029b02a802b102ad02ad03d70344034402f3017601cf033f033f016c02f201d102590299029a02a70299029a02a702b002ae02ac03ab033e033e02f1016b01ce033e033e016b02f101ce02580298029802a60298029802a602af02ad02ad03d20349033202f0017d01c103490332017d02f001c102570283028302b10297029702a502a802aa02aa03d00348033102ef017c01bd03470330017b02ec01bf0256027d028202b00295029602a402a702ab02a903ce0346032f02eb017a01bb0346032f017a02eb01bb0255027c027c02af0294029402a302a602aa02aa03d10343033002ee017501c003430330017502ee01c002560281028102ae0293029302a202ab02a702a703cf0342032f02ed017401bc033d032a016a02ea01be02550277028002ad0291029202a102aa02a802a60397033c032902e9016901b4033c0329016902e901b402540276027602ac0290029002a002a902a702a703cc0330033002e2017b01ad03300330017b02e201ad022b0281028102ab0281028102ab02a202a402a403c8032f032f02e1017a0170032c032c017902de01ab02290279028002aa0279028002aa02a102a502a30360032b032b02dd01780122032b032b017802dd012202270278027802a90278027802a902a002a402a403ca032e032e02e0017301ac032e032e017302e001ac022a027f027f02a8027f027f02a802a502a102a103c7032d032d02df0172016e03280328016802dc01aa02280274027e02a70274027e02a702a402a202a003260327032702db0167012003270327016702db012002260273027302a60273027302a602a302a102a103a80345031f02f0017701c1033802f0015b02c701cd023302b1026b02830289028f0297029b029d029e03a70343031d02ee017501c0033702ef015a02c601ca023202b0026a02820288028e0296029a029c029f039d0344031e02ef017601bd033602e8015302c501cc023102b0026a027d0287028e02950299029f029c039c0342031c02ed017401bc033502e7015202c401c9023002af0269027c0286028d02940298029e029d03990341031902ec017101bf033402e2014302c501cc022f02ae026702810285028c0293029f0299029a0398033b031402ea016601be033302e1014202c401c9022e02ad026502800284028b0292029e0298029b032f0340031802eb017001bb02fd02d4010902bf01cb022d02ad0265027701c6028b0291029d029b02980322033a030902e9016501b402fc02d3010702be01c8022c02ac0263027601c3028a0290029c029a029903a60330031d02e8017501b2032502ee015902c501ba022b02ab026a02810271027d029f02930295029603a5032e031b02e6017301b1032402ed015802c401b6022a02aa026902800270027b029e0292029402970398032f031c02e7017401af032302e6015102c101b8022902aa026902790265027c029d0291029702940397032d031a02e5017201ae032202e5015002c001b4022802a9026802780264027a029c0290029602950398032c031702e6016f01b1032302e0014202c301b9022902a80266027f026f0279029b02970291029203970328031302e4016401b0032202df014102c201b5022802a70264027e026e0276029a029602900293032d032b031602e5016e01ae02fb02d2010802bd01b7022702a70264027401a60278029902950293029003200327030702e30163019e02fa02d1010602bc01b3022602a60262027301a00275029802940292029103a402ec031002c5015701ba031002ec015702c501ba0225029f0267027d0267029f027d028c028e028e039b02eb030f02c4015601b6030e02e6014f02c301b90224029e0266027b0265029d027c028b028f028d039a02e5030d02c2014e01b5030d02e5014e02c201b50223029c0264027a0264029c027a028a028e028e039602de030a02c1014001b8030a02de014002c101b80222029b026102790261029b0279028f028b028b032902dd030902c0013f01b402f902d0010502bd01b70221029a0260027601a502990278028e028c028a02fa02cf02f702bc010301b302f702cf010302bc01b302200298019c0275019c02980275028d028b028b03830319031902e2017101ad02c502c5013702b901c7021d029f02670271029f0267027102850287028803820317031702e0016f01ac02c402c4013602b801c4021c029e02660270029e0266027002840286028902e10318031802e101700170029d029d00ef028901c6021b029d02650265029d0265026501c60289028602df0316031602df016e016e029c029c00ee028801c3021a029c02640264029c0264026401c30288028702de0315031502de016d01ab029b029b00cb028901c60219029b0261026f029b0261026f028901c6028402dc0312031202dc016201aa029a029a00ca028801c30218029a0260026e029a0260026e028801c30285033f033f02da02da016c016c033602ab0153029f01a9015302ab01a9029f0271027d02810281027d0282033d033d02d802d8016a016a033502aa0152029e01a3015202aa01a3029e0270027c02800280027c0283033b032a02d802d4016a0166032302a80151029b0197013d02a501a80297026f02770283027f027902800339032802d602d001680161032202a70150029a0165013c02a401a20296026e02760282027e027802810328032802d202d201640164032102a2013c02930196013c02a201960293026d0274028102810274027e0326032602ce02ce015f015f032002a1013b02920163013b02a101630292026c0273028002800273027f033e02ea02d902bf0155016b030e02aa014f029d01a3014b029701a7028f0265028302770279027b027c033c02e402d702bd014d0169030d02a9014e029c019f014a0295019d028e0264028202760278027a027d02e902e902be02be01540154030c02960147028e01a10147029601a1028e0263027d02760276027d027a02e302e302bc02bc014c014c030b02940146028d019a01460294019a028d0262027c02750275027c027b032902dc02d302bd013f0169030802a4013a029501a2014902930195028c026002810274027d02760278032702ce02cf02bb01040167030702a301390294019e01480291011a028b025f02800273027c02750279033a02a702d70299014d016502d702a7014d029901650101028101a6027d01a60281027d02740276027602db02a602bc0298014c013e02d502920145028b016000ff028001a0027c019c0279027b02730277027502cd029002ba028a0144010202ba02900144028a010200fd02780199027a01990278027a027202760276032702a102d102910139016302d102a10139029101630100027f019402790194027f027902770273027302a002a0029002900138013802cd027e00fe0278015e00fe027e015e0278011802740276027602740272027302730275027500fc00fc0275027300fc027500fc00fc027300fc027500fc027302750275027302730314031402d402d40166016602c302970135028901a70135029701a7028902830265026f026f026502700313031302d202d20164016402c202960134028801a10134029601a1028802820264026e026e02640271031202d002d002cc016101620293029301330285019500c9028101a60271028101a60271026d0260026e031102ce02ce02ca015f015d0292029201320284016000c8028001a00270028001a00270026c025f026f02ca02ca02ca02ca015d015d027f027f00c7026f019400c7027f0194026f027f0194026f026f0194026c02c802c802c802c8015c015c027e027e00c6026e015e00c6027e015e026e027e015e026e026e015e026d03340334029f029f014301a90334029f0143029f01a90143029f029f01a902670267026a0267026a026a03330323029e029d014201a30323029e0142029d01a3013d0297029701a802650265026b02660269026903220322029c029c0141019f03210296013c029501a2013c0296029501a202630264026a0264026a02680320032002940294013b019e03200294013b0294019e013b02940294019e026202620269026202690269030a030a029b029b0140019702c1028f0131028901a70131028f028901a7026b026102650261026502660308030802930293013a019602c0028e0130028801a10130028e028801a1026a02600264026002640267030902d3029a0299013f01650295028e012f0287019d00ed027d027101a6026a01a50267026002630264030702d102920291013901630294028d012e0286019a00ec027c027001a00269019c0266025f026202650298029802980298013e013e0269027b00eb0265019c00eb027b0265019c0269019c0265019c026502620290029002900290013801380268027a00ea0264019900ea027a026401990268019902640199026402630306028c028c0285012d0195028c028c012d0285019500c50267026701a50267026701a5025e0260026002cb028b028b0284012c01600279027900e9026f019400c402660265019c02660265019c01930261025f02c902780278026e00e8015e0278027800e8026e015e00c3026402640199026402640199011402600260026102610261026100c201930261026100c20261019300c2026102610193026102610193026101930193038b02f002f002b7015b019102f002f0015b02b7019102b1023302330257023302330257025a025c025c038a02ef02ef02b6015a018e02ee02ee015902b5019002b00231023202560231023202560259025d025b038902ed02ed02b40158018d02ed02ed015802b4018d02af0230023002550230023002550258025c025c038802ec02ec02b50157019002ec02ec015702b5019002ae022f022f0256022f022f0256025d02590259038702eb02eb02b40156018d02ea02ea015502b3018f02ad022d022e0255022d022e0255025c025a0258038602e902e902b20154018c02e902e9015402b2018c02ac022c022c0254022c022c0254025b0259025902e802e802ab025d0153015302e802ab0153025d015302ab01530153025d022b022b022b02560256025602e702e602aa025c014f015202e602aa014f025c015202a801510151025a02290229022a02570255025502e502e502a9025b014e014e02e402a7014d0259015002a7014d0150025902270228022802560256025402e302e302a60258014c014c02e302a6014c0258014c02a6014c014c025802260226022602550255025503dd02f602f602f6017f017f02f602f602f6017f017f023902390251025102390251025102510251025203dc02f502f502f5017e017e02f502f502f5017e017e023802380250025002380250025002500250025303cd02f402f002f00177017d02f402f002f00177017d02330233025302470237024d024f024d024f025003cb02f302ef02ef0176017c02f302ef02ef0176017c02320232025202460236024c024e024c024e025103cc02ee02ee02e80175017502ee02ee02e801750175022b023102510245023102450251024b024b024e03ca02ed02ed02e70174017402ed02ed02e701740174022a023002500244023002440250024a024a024f03c902ec02ec02e20171017b02ec02ec02e20171017b0225022f02510245022f025102450249024b024c03c802eb02eb02e10170017a02eb02eb02e10170017a0224022e02500244022e025002440248024a024d03c802e602e602e0016f017302e602e602e0016f017302240229024f02430229024f02430241024d024a03c702e502e502df016e017202e502e502df016e017202230228024e02420228024e02420240024c024b03c602de02de02de016d017902de02de02de016d017902220222024d02410222024d0241024d02410248035e02dd02dd02dd011f017802dd02dd02dd011f017802210221024c02400221024c0240024c02400249036302f202da02da016c016c02f202da02da016c016c018b018b02510251023502450245024502450246034f02f102d902d9016b016b02f102d902d9016b016b0188018802500250023402440244024402440247036102ea02d802d40166016a02ea02d802d40166016a014b018a024f024d022d0247023f024102430244033902e902d702d30165016902e902d702d30165016901470187024e024c022c0246023e024002420245036002e402d202d20164016402e402d202d201640164014a014a024b024b02270245023d023d02450242032602e302d102d10163016302e302d102d10163016301460146024a024a02260244023c023c02440243035e02dc02d002d00162016802dc02d002d00162016801490149024b024902210245023d0245023d0240030002db02cf02cf0117016702db02cf02cf0117016701450145024a024802200244023c0244023c0241035f02d602d602cc0161016102d602d602cc0161016100d1018902450245018902450245023d023d023e031102d502d502cb0160016002d502d502cb0160016000ce018602440244018602440244023c023c023f035d02ce02ce02ca015d015f02ce02ce02ca015d015f00d0014802430241014802430241023f023b023c02c802cd02cd02c90113015e02cd02cd02c90113015e00cd014402420240014402420240023e023a023d035c02c802c802c8015c015c02c802c802c8015c015c00cf00cf023d023d00cf023d023d023d023d023a023b023c023c023c01110111023c023c023c0111011100cc00cc023c023c00cc023c023c023c023c023b038502c702c702b7015b015b02c702c702b7015b015b0253021f02330233021f02330233023702370238038402c602c602b6015a015a02c602c602b6015a015a0252021e02320232021e02320232023602360239038302c502c502b50157015902c502c502b5015701590251021d022f0231021d022f0231023902350236038202c402c402b40156015802c402c402b4015601580250021c022e0230021c022e0230023802340237036202bf02bf02b30155015502bf02bf02b30155015502470185022d022d0185022d022d023702370234034e02be02be02b20154015402be02be02b20154015402460182022c022c0182022c022c02360236023502e202c5029f025d0143015302c5029f025d01430153025101370239018b021d0225022b022f0231023202e002c4029e025c0142015202c4029e025c014201520250013602380188021c0224022a022e0230023302e102c3029d025c0142014f02c3029d025c0142014f024f01350237018a021b02240229022d0233023002df02c2029c025b0141014e02c2029c025b0141014e024e013402360187021a02230228022c0232023102de02c1029b025a0140015102c1029b025a01400151024d01310237018a0219022202290233022d022e02dc02c0029a0259013f015002c0029a0259013f0150024c0130023601870218022102280232022c022f02dd02bd02990259013f014d02bd02990259013f014d024500fb023501890184022102270231022f022c02db02bc02980258013e014c02bc02980258013e014c024400f9023401860181022002260230022e022d02a5029702970257013d013d029702970257013d013d024f01350233014b0135014b023302290229022a02a2029602960256013c013c029602960256013c013c024e01340232014701340147023202280228022b02a4029502930256013a013c029502930256013a013c024b012f0231014a01330149022f022b0227022802a10294029202550139013b0294029202550139013b024a012e0230014601320145022e022a0226022902a30291029102550139013902910291025501390139024300fa022d014800fa0148022d02290229022602a00290029002540138013802900290025401380138024200f8022c014400f80144022c022802280227024d028f028f02330131014b028f028f02330131014b024d01310233014b01310233014b022202240224024c028e028e023201300147028e028e023201300147024b012f0231014a012f0231014a022102250223024a028d028d0230012e0146028d028d0230012e0146024a012e02300146012e023001460220022402240249028c028c022f012d0149028c028c022f012d01490249012d022f0149012d022f01490225022102210248028b028b022e012c0145028b028b022e012c0145024100f7022d014800f7022d01480224022202200240028a028a022c00f50144028a028a022c00f50144024000f5022c014400f5022c014402230221022102b902b9023902390137013702b9023902390137013702390239013701370217021d021d021d021d021e02b802b8023802380136013602b8023802380136013602380238013601360216021c021c021c021c021f028902890237023301310135028902370233013101350237023301310135012b021f01850219021b021c028802880236023201300134028802360232013001340236023201300134012a021e01820218021a021d0287028702310231012f012f028702310231012f012f02310231012f012f00e1021d01840184021d021a0286028602300230012e012e028602300230012e012e02300230012e012e00e0021c01810181021c021b02850285022f022f012d01330285022f022f012d0133022f022f012d013300c1021d0184021d0184021802840284022e022e012c01320284022e022e012c0132022e022e012c013200c0021c0181021c01810219021f021f021f021f012b012b021f021f021f012b012b021f021f012b012b021f012b012b012b012b0216021e021e021e021e012a012a021e021e021e012a012a021e021e012a012a021e012a012a012a012a0217037d037d037d037d037d009b020f020f020f020f0214020f020f020f0214020f020f0214020f02140214037c037b037b037b037b009a02090209020902090215020e020e020e0213020e020e0213020e02130213037a037a0377037703770097020102080208020802140208020802080214020d020d0212020d02120212037603760376037103710088020002000207020702130200020702070213020702070213020c021102110370037003700370036d005d01ff01ff01ff0206021201ff01ff0206021201ff0206021202060212021002110211021102110211002101fe01fe01fe01fe021101fe01fe01fe021101fe01fe021101fe02110211037b037b035b035b035b009a021501f701f701f7020901f701f701f70209020b020b020e020b020e020e03790379035a035903590099021401f101f601f6020801f101f601f6020802050205020f020a020d020d037503750358035803550096021301f001f001f5020701f001f001f5020701fd0204020e0204020e020c036f036f0354035403540087021201ef01ef01ef020601ef01ef01ef020601fc01fc020d01fc020d020d0359035903590359034d0099020f01e501e501f4020501e501e501f40205020f01f4020501f40205020a0357035703570357034c0098020e01e401e401ee020401e401e401ee0204020e01ee020401ee0204020b037a036c034b034b034b0097021401d301d301d3020f01f101f101f102010205020502080205020802080378036a034a034503450094021301cd01d201d2020e01eb01f001f00200020302030209020402070207037403660344034403410086021201cc01cc01d1020d01ea01ea01ef01ff01fb02020208020202080206036e0364034003400340005c021101cb01cb01cb020c01e901e901e901fe01fa01fa020701fa02070207035803530349034903380096020e01c101c101d0020b01e301e301ee01fd020901f3020301f302030204035603510343034303370093020d01c001c001ca020a01e201e201e801fc020801ed020201ed020202050348033f0348033f03340092020801a901bf01cf020501bf01e101ed01fb020801cf020501ed01fb02020342033b0342033b03330084020701a801be01c9020401be01e001e701fa020701c9020401e701fa0203036b036b031f031f031f008c021301cd01cd01cd020901cd01cd01cd020901fd01fd020001fd0200020003690369031e031903190077021201c701cc01cc020801c701cc01cc020801fb01fb020101fc01ff01ff034003400318031803150058021101c601c601cb020701c601c601cb020701f901fa020001fa020001fe0206020601ff01ff01ff0020021001c501c501c5020601c501c501c5020601f801f801ff01f801ff01ff03520352031d031d0310008b020d01ba01ba01ca020501ba01ba01ca0205020101f201fb01f201fb01fc0350035003170317030f0076020c01b901b901c4020401b901b901c40204020001ec01fa01ec01fa01fd033e033e031c0314030a0075020701a701b801c9020301a701b801c90203020001ce01fd01ec01f901fa033a033a0316031203090057020601a601b701c3020201a601b701c3020201ff01c801fc01e601f801fb03090309030903090306005501ff01a501a501c801fb01a501a501c801fb01ff01c801fb01c801fb01f801fa01fa01fa01fa01f9001f01fe01a401a401c201fa01a401a401c201fa01fe01c201fa01c201fa01f90377034b034b02f602f60097020f020f017f017f01d301d901e501e501f101e501e501f101f401f601f603750349034902f502f40096020e020e017d017e01d201d801e301e401f001e301e401f001f301f701f503730347034702f302f30095020d020d017c017c01d101d701e201e201ef01e201e201ef01f201f601f603550338033802f402f40096020b020b0177017701d001d601df01df01ee01df01df01ee01f701f301f303470336033602f302f2009502050205016c017601cf01d501bd01de01ed01bd01de01ed01f601f401f2031b030e030e02f102f1008a01fd01fd016b016b01ce01d401b601b601ec01b601b601ec01f501f301f3036a034a033202f002f00094020e0209017d017d01cd019101c101c101f701e301e301eb01ee01f001f003680348033002ef02ec0092020d0208017b017c01cc019001ba01c001f601e101e201ea01ed01f101ef03650346032c02eb02eb0085020c0207017a017a01cb018f01b901b901f501e001e001e901ec01f001f003510337032502ee02ee0093020a02050175017501ca018e01b201b201f401de01de01e801f101ed01ed033d0335032302ed02ea009102040203016a017401c9018d01a301b101f301bc01dd01e701f001ee01ec0313030d030802e902e9007401fc01fb0169016901c8018c01a101a101f201b501b501e601ef01ed01ed03630331033102e202e2008e02080208017b017b01c7018b01bf01bf01f101bf01bf01f101e801ea01ea0361032f032f02e102de0082020702070179017a01c6018a01b801be01f001b801be01f001e701eb01e9035f032b032b02dd02dd005b020602060178017801c5018901b701b701ef01b701b701ef01e601ea01ea034f0324032402e002e0008d020402040173017301c4018801b101b101ee01b101b101ee01eb01e701e703390322032202df02dc0080020202020168017201c3018701a201b001ed01a201b001ed01ea01e801e603110307030702db02db005601fa01fa0167016701c2018601a001a001ec01a001a001ec01e901e701e70345034502f002f002c70094020b01f7015b017701c1015b01f7017701c101db01df01e301df01e301e40343034302ee02ee02c60093020a01f6015a017501c0015a01f6017501c001da01de01e201de01e201e5033f033002ef02e802c50092020501f60159017501ba015301f1017601bf01ad01bd01e501de01e101e2033d032e02ed02e602c40091020401f50158017301b9015201f0017401be01ac01b601e401dd01e001e3032a032a02e702e702c1008f020301f00151017401b8015101f0017401b8019701bc01e301bc01e301e00328032802e502e502c00083020201ef0150017201b7015001ef017201b7019601b501e201b501e201e1033402ec02ec02c502c5009201f401f40157015701b2014301e5017101bd017101e501bd01dc01de01de032302ea02e602c402c3009101f301ee014f015601b1014201e4016f01b6016601e301bc01af01df01dd032102e402e402c202c2009001ed01ed014e014e01b0014101e2016401b5016401e201b5019f01de01de02c102c102c102c102c1008f01df01df0140014001af014001df014001af014001df01af01df01af01af02e202e202e202e202b9008e01e501e50137017101ad013701e5017101ad01e5017101ad017101ad01da02e002e002e002e002b8008d01e401e40136016f01ac013601e4016f01ac01e4016f01ac016f01ac01db031f031f031f02b702b7008c01f701f7015b015b019101f7015b015b0191015b015b019101d601d801d8031d031d031d02b602b5008b01f601f60159015a019001f60159015a01900159015a019001d501d901d7031b031b031b02b402b4008a01f501f501580158018f01f501580158018f01580158018f01d401d801d803100310031002b502b5008b01f401f401570157018e01f401570157018e01570157018e01d901d501d5030e030e030e02b402b3008a01f301f301550156018d01f301550156018d01550156018d01d801d601d4030c030c030c02b202b2008901f201f201540154018c01f201540154018c01540154018c01d701d501d503760305030502b102b10088020902090129012901f7019101c101c101cd01c101c101cd01d001d201d203740304030402b002ae0086020802080127012801f6019001bf01c001cc01bf01c001cc01cf01d301d103720302030202ad02ad007d020702070126012601f5018f01be01be01cb01be01be01cb01ce01d201d2035402ff02ff02b002b00087020502050127012701f4018e01bd01bd01ca01bd01bd01ca01d301cf01cf034602fd02fd02af02ad008502030203011d012601f3018d01bb01bc01c901bb01bc01c901d201d001ce031a02f902f902ac02ac007301fb01fb011c011c01f2018c01b401b401c801b401b401c801d101cf01cf036902ff02da029f029f0077020802010127012701f1018b01a901a901d301ba01ba01c701ca01cc01cc036702fd02d4029d029b0071020702000123012601f0018a01a701a801d201b801b901c601c901cd01cb032b02f802cc029902990054020601ff0122012201ef018901a601a601d101b701b701c501c801cc01cc035002fe02d9029e029e0076020401fd0125012501ee018801a301a301d001b601b601c401cd01c901c9033c02fc02d3029c029a0070020201fb011b012401ed0187019d01a201cf01b401b501c301cc01ca01c8030702f702cb02980298005101fa01f9011a011a01ec0186019c019c01ce01b301b301c201cb01c901c9036202bf02bf028902890067020002000123012301eb018501a701a701cd01a701a701cd01c401c601c602dd0299029902870285004901ff01ff011f012201ea018401a501a601cc01a501a601cc01c301c701c501e901cb01cb01c601c6001e01fe01fe011e011e01e9018301a401a401cb01a401a401cb01c201c601c6034e02be02be02880288006601fc01fc0121012101e8018201a101a101ca01a101a101ca01c701c301c302db0298029802860284004801fa01fa0117012001e70181019c01a001c9019c01a001c901c601c401c201e601c801c801c301c3001d01f801f80116011601e60180019b019b01c8019b019b01c801c501c301c30344030402da02ab029f0086020501f1010f012701e5015301d3016c01a901ad01b201ba01bd01bf01c00342030302d802a8029e0084020401f0010e012501e4015201d2016a01a801ac01b101b901bc01be01c1032f030202d402aa029b0082020301eb0109012601e3015101d2016a01a701ab01b101b801bb01c101be032d030102d002a7029a007c020201ea0108012401e2015001d1016801a601aa01b001b701b401c001bf02eb02fd02bf02aa029d008501f301e30109012301df014f01d0015501a3017001af01b601c101bb01bc02e502fb02bd02a7029c008301ed01e10108011b01de014e01cf014d01a2016e01ae01b501c001b401bd02a902f8029902a90299008101cf01bf00f3012201bd014d01cf014d019d012201ae01b401bf01bd01b4033e02d802d90297028f007501fd01f0010d012501e3014b01cd016b01a7019701a301c101b601b801b9033c02d202d70293028e007001fc01ef010c012101e2014a01cc016901a6019601a101c001b501b701ba032902d002d30295028c006e01fb01ea0105012401e1014901cc016901a5019501a201bf01b401ba01b7032702ca02cf0291028b005301fa01e90104012001e0014801cb016701a4019401a001be01b301b901b802e902d702be0296028e007401f201e20107012101de014701ca015401a10165019f01bd01ba01b401b502e302d102bc0292028d006f01ec01e00106011901dd014601c9014c01a00163019a01bc01b901b301b602a602cf02980294028b006d01ce01be00f2012001bc014501c9014c019c011a019e01bb01b801b601b3029002c9028a0290028a005001c801b700f1011801b5014401c80144019b0118019901b401b701b501b4033302d802d802970297008401ee01ee010d010d01df013d01c1016601a3016601c101a301af01b101b1032202d602d202960293008001ed01e80107010c01de013c01c0016401a1016101bf01a201ae01b201b0032002ce02ce02920292007b01e701e70106010601dd013b01be015f01a0015f01be01a0019e01b101b102c002bd02bd02950295008301de01de0105010501dc013a01bd013f019f013f01bd019f01b201ae01ae029402bb029102940291007f01bc01b100f2010401af013901bc0139019a010401bb019e01b101af019e02e102d402d402a50289008201e301e300ef012301db013501c10166019701c101660197017001ab01ac02df02d202d202a20288008001e201e200ee012101da013401c00164019601c001640196016e01aa01ad02a402cc02cc02a40285007e01bf01bf00bf012201ad013301bf0161019501bf01610195012201ad01aa02a102ca02ca02a10284007a01be01be00be012001ac013201be015f019401be015f0194012001ac01ab02fd02fd02830283026b0071020301cd0109011d01c1010901cd011d01c1019701a301a701a301a701a802fb02fb02810281026a006b020201cc0108011b01c0010801cc011b01c0019601a201a601a201a601a902f902bd027d02710267006501fb01cc0105011b01bf00fb01c7011c01ba0195019d01a901a101a501a602cf02910277026f0265004701fa01cb0104011701be00fa01c6011a01b90194019c01a801a001a401a7028b028b026502650261004301f901c600f7011a01b800f701c6011a01b80193019c01a7019c01a701a401b701b701a601a601a5001c01f801c500f6011601b700f601c5011601b70192019b01a6019b01a601a502fc02d70282027d026a007001ed01ca0107010b01bd010101ba011b01b2016501a9019d019f01a101a202fa02d1028002790269006a01e701c90106010301bc010001b8011501b1016301a8019c019e01a001a302bc02d50270027b0266006401ec01c400f9010a01b600ff01b9011901b1016001a7019c019a01a301a0029002cd026e02760264004601e601c300f8010201b500fe01b7011301b0015e01a6019b019901a201a102bc02bc027c027c0269006f01dd01b600ff010301af00ff01b6010301af013e01a3019a01a3019a019e02900290027802780268006901b001b400fe00f101ae00fe01b400f101ae013801a2019901a20199019f02f7027c027c02650265006301c901c90103010301bb00e701a7011a01a3011a01a701a3019a019c019c028a0276026402630260004201c801c300f5010201b400e501a6011801a2011401a501a10199019d019b01b301a001a0019c019c001b01c201c200f400f401b300e301a4011201a0011201a401a00198019c019c02ba027a027a02640264006201b501b500fd00fd01ae00e601a10102019f010201a1019f019d019901990275027502620262025f004101b301a000e400fc019e00e401a000fc019e00f0019c019a019c019a019801990199019901990199001a019b019b00e200e2019900e2019b00e2019900e2019b0199019b0199019902d302d3028102810267006e01e101ba00ed011b01ad00ed01ba011b01ad01a90165019501650195019602d102d1027f027f0266006a01e001b900ec011901ac00ec01b9011901ac01a80163019401630194019702cb02790279026f0261006101b801b800e9011501ab00b901a7011a019701a7011a019701600193019402c902740274026d0260004501b701b700e8011301aa00b801a60118019601a601180196015e019201950260026002600260025e004001a501a500b50114019500b501a50114019501a50114019501140195019201940194019401940193001901a401a400b40112019400b401a40112019401a401120194011201940193031e02da02da025d025d007701f101f1010f010f01d901d301530153018b01530153018b018e01900190031c02d802d8025c025a007501f001f0010d010e01d801d201510152018a01510152018a018d0191018f031a02d602d602590259007301ef01ef010c010c01d701d1015001500189015001500189018c01900190030f02d902d9025c025c007601ee01ee010d010d01d601d0014f014f0188014f014f01880191018d018d030d02d702d7025b0259007401ed01ed010b010c01d501cf014d014e0187014d014e01870190018e018c030b02d502d502580258007201ec01ec010a010a01d401ce014c014c0186014c014c0186018f018d018d02bf02bf024702330233006701eb01cd01090109019101cd010901090191014b014b01850188018a018a02bd02bd02450231022f006501ea01cc01050108019001cc0105010801900149014a01840187018b018902bb02bb023f022d022d004f01e901cb01040104018f01cb01040104018f0148014801830186018a018a02be02be024602320232006601e801ca01070107018e01ca01070107018e014701470182018b0187018702bc02bc02440230022e006401e701c901030106018d01c901030106018d014501460181018a0188018602ba02ba023e022c022c004c01e601c801020102018c01c801020102018c014401440180018901870187023502350235021d021d005f01c701c700fb00fb018b01c700fb00fb018b00fb00fb018b018201840184022d022d022d021b0219003f01c601c600f700fa018a01c600f700fa018a00f700fa018a01810185018301890189018901840184001801c501c500f600f6018901c500f600f6018900f600f60189018001840184023402340234021c021c005e01c401c400f900f9018801c400f900f9018800f900f90188018501810181022c022c022c021a0218003e01c301c300f500f8018701c300f500f8018700f500f8018701840182018001860186018601810181001701c201c200f400f4018601c200f400f4018600f400f40186018301810181037102b102b102b10253008801f701f701f700df0129015b015b0177017d015b0177017d0177017d017e036f02b002b002b00252008701f601f601f600de0128015a015a0176017c015a0176017c0176017c017f036602b002ab02ab0251008601f601f101f100de012701530153016c017f01590175017b0175017b017c036502af02aa02aa0250008501f501f001f000dd012601520152016b017e01580174017a0174017a017d036102aa02aa02a5024d008201f001f001eb00dd0123014b0151016a017d0151016a017d01730179017a036002a902a902a4024c008101ef01ef01ea00dc0122014a01500169017c01500169017c01720178017b035e02a402a402a40249007e01ea01ea01ea00dc011f014901490168017b01490168017b0168017b0178035d02a302a302a30248005a01e901e901e900db011e014801480167017a01480167017a0167017a0179034102ae029f029f0251008601f401e501e500da012701430143017f016c015701710175017101750176032c02ad029d029d0250008501f301e301e300d6012601420142017e016b015601700174017001740177033b02a8029e0297024f008401ee01e401e300d90125013d0142017d016a014f01660177016f01730174032802a7029c0295024e008301ed01e201e100d50124013c0141017c0169014e01650176016e01720175033902a202960296024b008001e801e201e200d80121013c013c017b0168014701640175016401750172032602a102940294024a007f01e701e001e000d40120013b013b017a016701460163017401630174017302de029b029b0289024d008201df01df01db00cb01230131014001770166014001770166016d016f017002a4029902990287024c008101bd01bd01ad00bf0122012f013f01760165013f01760165011f016e017102dc029302930288024b008001de01de01da00ca01210130013a01750164013a0175016401620171016e02a1029102910286024a007f01bc01bc01ac00be0120012e01390174016301390174016301170170016f02490285028502850249007e01710171017100a9011f012d012d01710162012d0171016201710162011f030202ad028302830247007d01f301c101c100d6011d01090109017d017701550166016a0166016a016b02d602ac027d027d0246007301f201ba01ba00d1011c01070107017c017601540165016901650169016c030102a7028202810245007c01ed01c001bf00d5011b01010108017b0175014d0161016c01640168016902ce02a6027c02790244006d01ec01b901b800d0011a00ff0106017a0174014c0160016b01630167016a030002a1028002800241007a01e701be01be00d4011701000100017901730145015f016a015f016a016702c802a0027802780240005201e601b701b700cf011600fe00fe017801720144015e0169015e0169016802d0029a028102710245007c01de01b201ad00c9011b00ed010501750171013f016c016101620164016502800298027702650244006d01b601a3019700bd011a00eb010301740170013e016b016001170163016602ce0292027f02700243007b01dd01b101ac00c8011900ec00ff0173016f0139016a015f015d01660163027e0290027402640242006901b501a2019600bc011800ea00fd0172016e01380169015e01130165016402410284026f026f0241007a016f0166016600a8011700e900e9016f016d012c0166015d0166015d011702ca02800280026f023f007a01b101b101ab00c7011500bd0104016a01660104016a0166015d015f0160026e027602760260023e006001a101a1019500bb011400b70102016901650102016901650113015e016102c8027e027e026e023d007901b001b001aa00c6011300bc00fe0168016400fe01680164015c0161015e026c02730273025f023c004401a001a0019400ba011200b600fc0167016300fc0167016301110160015f023d026e026e026d023d007901640164016100a7011300bb00e80164016200e8016401620161015c0113023b026c026c026c023b0078015f015f015f00a6011100ba00ba015f015d00ba015f015d015f015d01110319029f029f025d0239007701e501e501d900da010f017f01370143015301370143015301570159015a0317029e029e025c0238007601e401e401d800d9010e017e01360142015201360142015201560158015b031402970297025c0237007501e301e301d800d9010d017d0135014201510135014201510155015b0158031302960296025b0236007401e201e201d700d8010c017c0134014101500134014101500154015a0159030a028f028f025a0237007501df01df01d600d7010d017701310140014f01310140014f015b015501560308028e028e02590236007401de01de01d500d3010c01760130013f014e0130013f014e015a0154015702f9027d027d02590235007301bd01bd01d500d3010b016c00fb013f014d00fb013f014d01590157015402d5027b027b02580234007201b601b601d400ce010a016b00f9013e014c00f9013e014c01580156015502d4029d028302570233007101e301c1019100d60109017d00ef0109015b0135013d014b014f0151015202d2029c028202560232007001e201c0019000d50108017c00ee0107015a0134013c014a014e0150015302d0029502810256022f006e01e101bf019000d50105017b00ed010801590133013c0149014d0153015002ce029402800255022e006d01e001be018f00d40104017a00ec010601580132013b0148014c0152015102d3028e027d02560231007001de01bd018e00d30107017500ed01050157012f013a01470153014d014e02d1028d027c02550230006f01dd01bc018d00d20106017400ec01030156012e013901460152014c014f02cf027c02770255022d006d01bc01bb018d00d20103016a00e70104015500fa013901450151014f014c02cd027a02760254022c006c01b501b4018c00cd0102016900e60102015400f8013801440150014e014d0245027d027d022b0225006501ba01ba018b00d100fb017b00ed0101015300ed0101015301470149014a0243027c027c02290224006301b901b9018a00d000fa017a00ec00ff015200ec00ff015201460148014b02410279027902290222006101b801b8018a00d000f7017900e90100015100e9010001510145014b0148023d0278027802270221004e01b701b7018900cf00f6017800e800fe015000e800fe01500144014a01490244027b027b022a0224006401b601b6018800ce00f9017300eb00ff014f00eb00ff014f014b014501460242027a027a02280223006201b501b5018700cd00f8017200ea00fd014e00ea00fd014e014a0144014702400276027602280221006001b401b4018700cd00f5016800e500fe014d00e500fe014d014901470144023c0275027502260220004b01b301b3018600cc00f4016700e400fc014c00e400fc014c014801460145029b029b026b02330233007101df0177015b00cb0109017700cb015b010901310131013d014001420142029a0293026a02320231007001de0176015a00ca0107017500c901590108012f0130013c013f0143014102920292026902300230006f01dd0174015800c80106017400c801580106012e012e013b013e01420142028c028c0267022f022f006e01dc0171015700c50105017100c501570105012d012d013a0143013f013f028b02790265022e022d006d01af0170015600c40103016600b90155010400f7012c013901420140013e027602760263022c022c006c019f0165015400b70102016500b70154010200f500f501380141013f013f02810281026a022b022b006b01b20175015300c90101017500c90153010100ed00ed0143013a013c013c0280027f0269022a0229006a01b10174015200c800ff017300c70151010000eb00ec01420139013d013b027e027e026802280228006901b00172015000c600fe017200c6015000fe00ea00ea01410138013c013c02790279026602290229006a01af016f014f00c400ff016f00c4014f00ff00e900e90140013d0139013902780274026402280227006901ae016e014e00c300fd016400b8014d00fe00e500e8013f013c013a0138027302730262022602260068019e0163014c00b600fc016300b6014c00fc00e400e4013e013b013901390289028902330233021f006701db015b015b00cb00ef015b015b00cb00ef012b013101350131013501360288028802320232021e006601da015a015a00ca00ee015a015a00ca00ee012a01300134013001340137027102710231022b021d006501ad0159015300c900ed0159015300c900ed00e100fb0137012f01330134027002700230022a021c006401ac0158015200c800ec0158015200c800ec00e000f90136012e01320135026f026f022902290219006101ab0151015100c700e90151015100c700e900ad00fa013500fa01350132026e026e022802280218006001aa0150015000c600e80150015000c600e800ac00f8013400f80134013302670267022f0225021d006501710157014300c500ed0157014300c500ed00c1013700fb012d012f013002660266022e0224021c0064016f0156014200c400ec0156014200c400ec00c0013600f9012c012e01310265026502290224021b00630170014f014200c400eb014f014200c400eb00ad013500fa00f70131012e0264026402280223021a0062016e014e014100c300ea014e014100c300ea00ac013400f800f50130012f026102610222022202190061016d0140014000c200e90140014000c200e900a5013100f7013100f7012c0260026002210221021800600162013f013f00b500e8013f013f00b500e800a4013000f5013000f5012d021d021d021d021d0217005f01370137013700c100e10137013700c100e1013700c100e100c100e1012a021c021c021c021c0216005e01360136013600c000e00136013600c000e0013600c000e000c000e0012b037001d301d301d3017f005d01d301d301d3005d017f010f010f01270127010f01270127012701270128036e01d201d201d2017e005c01d201d201d2005c017e010e010e01260126010e01260126012601260129034001d201cd01cd017d005c01d001c101c100580177010901090129011d010d01230125012301250126032b01d101cc01cc017c005b01cf01bf01bf00540176010801080128011c010c01220124012201240127033a01c001ca01ba0175005701ca01c001ba00570175010101070127011b0107011b0127012101210124032701be01c901b80174005301c901be01b800530174010001060126011a0106011a012601200120012502dd01cc01cc01c7017b005b01bd01bd01ad0049017100fb01050127011b01050127011b011f0121012202a301cb01cb01c6017a005a01bb01bb01ab003d017000fa01040126011a01040126011a011e0120012302db01b901b901c40173005601b601b601ac0048016f00f900ff0125011900ff0125011901170123012002a001b701b701c30172005201b401b401aa003c016e00f800fe0124011800fe01240118011601220121024801c601c601c60179005a017001700170002f016d00f700f70123011700f70123011701230117011e017801c501c501c5017800590122012201220016011f00f600f60122011600f60122011601220116011f02f801cf01a901a9016c005401cf01a901a90054016c00f300f301270127010b011b011b011b011b011c02bb01ce01a701a7016b004f01ce01a701a7004f016b00f200f201260126010a011a011a011a011a011d02cf01c901a801a7016a005301bc01a301970047016600e700f2012501230103011d011501170119011a027801c801a601a50169004e01b4019d0195003b016500e500f1012401220102011c011401160118011b02cd01b5019601a10164004601b501a101960046016400e600e60121012100fd011b01130113011b0118027301b30194019c0163003a01b3019c0194003a016300e400e40120012000fc011a01120112011a0119024001c301a601a601680052016e01650165002e016200e500e50121011f00f5011b0113011b01130116016701c201a401a40167004d0120011a011a0015011700e300e30120011e00f4011a0112011a0112011702c901a201a201950161004501a201a201950045016100b300f1011b011b00f1011b011b011301130114025f019c019c019301600037019c019c01930037016000b000f0011a011a00f0011a011a011201120115023c01a001a00194015f0044016301630160002d015d00b200e40119011700e401190117011501110112015e019b019b0192015e00360118011801140014011300af00e20118011600e201180116011401100113023a015e015e015e015c002c015e015e015e002c015c00b100b10113011300b1011301130113011301100111011201120112011100130112011201120013011100ae00ae0112011200ae01120112011201120111031801c101c10191015b005801c101c101910058015b012900ef0109010900ef01090109010d010d010e031601c001c00190015a005701c001c001900057015a012800ee0108010800ee01080108010c010c010f030901ba01ba01900159005701b201b2018e00550157012700ed0105010700ed01050107010f010b010c030701b901b9018f0158005601b101b1018d00510156012600ec0104010600ec01040106010e010a010d02f701a301a3018d0155005101a301a3018d00510155011d00e70103010300e701030103010d010d010a02ba01a101a1018c0154004c01a101a1018c004c0154011c00e60102010200e601020102010c010c010b029901bf01a9018b0153005401bd016c015300490143012700bf010f00f300ed00fb0101010501070108029101be01a8018a0152005301bc016a015100470142012600be010e00f200ec00fa0100010401060109029801b101a30188014f005101b6016b015200480142012500bd010d00f200eb00f900ff010301090106029001b001a20187014e005001b50169015000460141012400bc010c00f100ea00f800fe010201080107028b01b801a7018a0151005301af0166014f00430140012300b9010d00f200e900f700ff010901030104027801b701a601890150005201ae0161014d003b013f012200b8010c00f100e800f600fe010801020105028a01a2019d0187014d0050019f0165014e0042013f011b00b3010b00f100e500f500fd010701050102027501a0019c0186014c004b019a0160014c0039013e011a00b2010a00f000e400f400fc0106010401030277016a01a3014b013d004701a3016a014b0047013d012500bd010900e700bd00e7010900ff00ff01000274016801a20149013c004501a2016801490045013c012400bc010800e500bc00e5010800fe00fe01010276016901a1014a013c0046019f016401470042013a012100b7010700e600bb00e50105010100fd00fe0273016701a00148013b0044019e015f0145003a0139012000b6010600e400ba00e30104010000fc00ff02750163019a014601390041019a0163014600410139011900b2010300e400b200e4010300ff00ff00fc0272015e01990144013800380199015e014400380138011800b1010200e200b100e2010200fe00fe00fd022d01a701a70185014b004f015501550135003f0131012300b9010900e700b9010900e700f700f900fa022701a601a60184014a004e014d014d01330031012f012200b8010800e500b8010800e500f600f800fb022c01a101a101820147004c015401540134003e0130012100b7010700e600b7010700e600f500fb00f8022601a001a001810146004b014c014c01320030012e012000b6010600e400b6010600e400f400fa00f9022101a501a501840149004e013f013f012f002b012d011f00b5010500e500b5010500e500fb00f500f6014801a401a401830148004d0104010400fa001200f7011e00b4010400e300b4010400e300fa00f400f70220019c019c01810145004b013e013e012e002a012c011700b0010300e400b0010300e400f900f700f40144019b019b01800144004a0102010200f8001100f5011600af010200e200af010200e200f800f600f501bb01bb011d01090109003d01bb011d0109003d0109011d003d0109010900e700e700e700f200f200f201b401b4011c01080108003c01ae011b0107003b0105011b003b0107010500e500e500e600f300f100f101b3019e011a01060104003a019e011a0106003a0104011500350103010300e300e400e400f200f200f001990199011401020102003401990114010200340102011400340102010200e200e200e200f100f100f1028701ad015301530137004901ad0153015300490137010f010f00bf00bf00e100ed00ed00ed00ed00ee028601ac015201520136004801ac0152015200480136010e010e00be00be00e000ec00ec00ec00ec00ef026501970151014b013500470166014f013d00430131010d010900b900bd00ad00ef00e700e900eb00ec026401960150014a013400460164014e013c00420130010c010800b800bc00ac00ee00e600e800ea00ed02630165013c0147012f004201650147013c0042012f0107010700b700b700ab00ed00e500e500ed00ea02620163013b0146012e004101630146013b0041012e0106010600b600b600aa00ec00e400e400ec00eb0260019501490149013300450162013a013a0040012d0105010500b500bb00a300ed00e500ed00e500e8025f01940148014801320044015d013901390037012c0104010400b400ba00a200ec00e400ec00e400e9019d011b014d010100fb003b011b014d0101003b00fb010b00f300b300b3003100ed00ed00e500e500e6019a0119014c00ff00f900390119014c00ff003900f9010a00f200b200b2003000ec00ec00e400e400e7019c011a0145010000fa003a0117013900ff003700f7010300f200b000b2002900eb00e900e700e300e401990118014400fe00f800380113013800fd003400f5010200f100af00b1002800ea00e800e600e200e5019b011600fe00fe00f60036011600fe00fe003600f600f100f100af00af001000e500e500e500e500e20198011200fc00fc00f40033011200fc00fc003300f400f000f000ae00ae000f00e400e400e400e400e3021b013501350135012b003f013501350135003f012b00ef00ef00ad00ad00ef00ad00ad00ad00ad00e0021a013401340134012a003e013401340134003e012a00ee00ee00ac00ac00ee00ac00ac00ac00ac00e1036d017f017f017f017f005d017f017f017f017f005d00da00da00da00de00da00da00de00da00de00de0364017e017d017d017d005c017e017d017d017d005c00d600d600d600df00d900d900dd00d900dd00dd035f017c017c017b017b005b017c017c017b017b005b00d100d500d500de00d500d500de00d800dc00dc035d017a017a017a0179005a017a017a017a0179005a00d000d000d400dd00d000d400dd00d400dd00db035c017801780178017800590178017801780178005900cf00cf00cf00dc00cf00cf00dc00cf00dc00dc031501770177015b015b005801770177015b015b005800df00cb00cb00d600cb00cb00d600d700d900d9031201750175015a0159005701750175015a0159005700de00c900ca00d500c900ca00d500d300da00d80311017301730158015800560173017301580158005600dd00c800c800d400c800c800d400ce00d900d90306015701570157015700550157015701570157005500da00c500c500d300c500c500d300da00d300d302cc0176016c0153015300540176016c01530153005400de00bf00bf00da00c900c900d100d300d500d502ca0174016a0152015100530174016a01520151005300dd00bd00be00d900c700c800d000d200d600d402c8017201680150015000520172016801500150005200dc00bc00bc00d800c600c600cf00cd00d500d502cb01560155014f014f005101560155014f014f005100d900b900b900d700c400c400ce00d600d200d202c9014e014d014e014d0050014e014d014e014d005000d500b300b800d300b800c300cd00d500d300cd023f016b016b014b014b004f016b016b014b014b004f00dd00bd00bd00d600bd00bd00d600ce00d000d0023d01690169014a0149004e01690169014a0149004e00dc00bb00bc00d500bb00bc00d500cd00d100cf023b0167016701480148004d0167016701480148004d00db00ba00ba00d400ba00ba00d400cc00d000d0023e0154015401470147004c0154015401470147004c00d800b700b700d300b700b700d300d100cd00cd023c014c014c01460145004b014c014c01460145004b00d400b200b600d200b200b600d200d000ce00cc023a0144014401440144004a0144014401440144004a00cf00b100b100cd00b100b100cd00cf00cd00cd0285017101430143013700490171014301430137004900da00da00a900bf00c100c500c900c500c900ca0284016f0142014201360048016f014201420136004800d900d900a800be00c000c400c800c400c800cb026f01660142013d0135004701660142013d0135004700d900d600a800bd00ad00b900cb00c400c700c8026e01640141013c0134004601640141013c0134004600d800d500a700bc00ac00b700ca00c300c600c9026d0161013c013c013300450161013c013c0133004500d500d500a700bb00ab00b800c900b800c900c6026c015f013b013b01320044015f013b013b0132004400d400d400a600ba00aa00b600c800b600c800c70261014001400131013100430140014001310131004300d700cb00a500b900a500cb00b900c200c400c40260013f013a0130012f0042013f013a0130012f004200d300ca00a400b700a300c900b800b500c500c3025f01390139012e012e004101390139012e012e004100d200c800a200b600a200c800b600b000c400c4025e012d012d012d012d0040012d012d012d012d004000c500c5009f00b5009f00c500b500c500b500b50219013101310131012b003f013101310131012b003f00cb00cb00a500ad00cb00a500ad00a500ad00c00218013001300130012a003e013001300130012a003e00ca00ca00a400ac00ca00a400ac00a400ac00c101ab01700109010900ef003d01700109010900ef003d00d600d6002f00cb00ad00b900bd00b900bd00be01aa016e0108010800ee003c016e0108010800ee003c00d500d5002e00ca00ac00b800bc00b800bc00bf016101650107010100ed003b01650107010100ed003b00d500d1002e00c900ab00b300bf00b700bb00bc015f01630106010000ec003a01630106010000ec003a00d400d0002d00c800aa00b200be00b600ba00bd015d016000ff00ff00e90037016000ff00ff00e9003700d000d0002d00c700a100b200bd00b200bd00ba015c015e00fe00fe00e80036015e00fe00fe00e8003600cf00cf002c00c600a000b100bc00b100bc00bb0195013f010500fb00ed003b013f010500fb00ed003b00d300c9002b00c500a300bf00b300b500b700b801940139010400fa00ec003a0139010400fa00ec003a00d200c7002900c400a200be00b200b400b600b90160013e00ff00f900eb0039013e00ff00f900eb003900ce00c8002a00c400a100bd00b200b000b900b6015e013800fe00f800ea0038013800fe00f800ea003800cd00c6002800c300a000bc00b100af00b800b70193012c00f700f700e90037012c00f700f700e9003700c400c4002500c2009e00b900b000b900b000b4019200e800f600f600e8003600e800f600f600e8003600b800b8000e00b5009d00b800af00b800af00b501150103010300e700e700350103010300e700e7003500d200bd002900b9002900bd00b900b000b200b20113010200fd00e600e50034010200fd00e600e5003400cd00bc002800b8002700bb00b700af00b300b1011100fc00fc00e400e4003300fc00fc00e400e4003300cc00ba002600b6002600ba00b600ae00b200b2011400f500f500e500e5003400f500f500e500e5003400c300b7002400b5002400b700b500b300af00af011200f400e400e400e3003300f400e400e400e3003300b600b6002300b4000d00b200b000b200b000ae011000e200e200e200e2003200e200e200e200e2003200b100b1000c00af000c00b100af00b100af00af0133012f00ed00ed00e10031012f00ed00ed00e1003100c900c9002b00c100bf00a300ab00a300ab00ac0132012e00ec00ec00e00030012e00ec00ec00e0003000c800c8002a00c000be00a200aa00a200aa00ad00c700eb00eb00bd00ad002900eb00eb00bd00ad002900c700bd002900ad00bd002900ad00a100a100aa00c600ea00ea00bc00ac002800ea00ea00bc00ac002800c600bc002800ac00bc002800ac00a000a000ab016d016d00cb00cb00cb002f016d00cb00cb00cb002f00cb00cb00cb002f00a500a500a800a500a800a80162016200ca00c900c9002e016200ca00c900c9002e00ca00c900c9002e00a300a300a900a400a700a7015d015d00c800c800c7002d015d00c800c800c7002d00c800c800c7002d00a100a200a800a200a800a6015c015c00c600c600c6002c015c00c600c600c6002c00c600c600c6002c00a000a000a700a000a700a7012d012d00c500c500c1002b012d00c500c500c1002b00c500c500c1002b00a9009f00a3009f00a300a4012c012c00c400c400c0002a012c00c400c400c0002a00c400c400c0002a00a8009e00a2009e00a200a500e900e900c400b900ad002900e900c400b900ad002900c400b900ad002900a8002500a5009e00a100a200e800e800c300b800ac002800e800c300b800ac002800c300b800ac002800a7002400a4009d00a000a300bb00bb00b700b700ab002700bb00b700b700ab002700b700b700ab002700a7002400a3002400a300a000ba00ba00b600b600aa002600ba00b600b600aa002600b600b600aa002600a6002300a2002300a200a100c200c200c200a500a5002500c200c200a500a5002500c200a500a5002500a500a50025009c009e009e00b500b500b500a400a3002400b500b500a400a3002400b500a400a3002400a400a300240022009f009d00b400b400b400a200a2002300b400b400a200a2002300b400a200a2002300a200a20023000b009e009e009f009f009f009f009f0022009f009f009f009f0022009f009f009f0022009f009f0022009f00220022021502150215021502150215009a009a009a009a009a009a009a009a009a009a009a009a009a009a009a02140214020f020f020f020f009b00970097009700970097009700970097009900990099009900990099020e020e020e020e020b020b009a00940094009600960094009400960096009a00960096009600960098020a020a020a020a020a020a00990093009300930093009300930093009300990093009300930093009902130209020901f701f701f7009a009a008800880088008c009400940094009400940094009600960096020d0205020501f601f601f400990099008600860087008b00920092009300920092009300970095009501f501f301f301f501f301f300960096007d00850085008a00850091009100850091009100960096008a0208020801f101f101e501e5009900970077008600860077009700860086008e009200920092009200930204020401ee01ee01e401e4009800960076008400840076009600840084008d00910091009100910094020301f001f001e301e301df009600960075007500840071009400820085008200940085008f0091009101ed01ed01e201e201de01de009500930070007400800070009300800074007c0092008300830092009001dd01dd01dd01dd01dd01dd00910091006f006f007b006f0091007b006f007b0091006f006f0091009101e101e101e101e101e101dc00920092006e006e0083006e0092006e0083006e0092008300920083008301eb01eb01eb01eb01db01db00940094006700820082006700940082008200940082008200820082008d01e801e801e801e801da01da00930093006600800080006600930080008000930080008000800080008e02010201020101d901d901d9009700970077007700770097007700770077007700770077008b008b008b01fd01fd01fd01d801d801d6009600960075007500760096007500750076007500750076008c008a008a01f201f201f201d701d501d5009500950073007400740095007300740074007300740074008b008b008901d401d401d401d401d401d4008a008a007200720072008a007200720072007200720072008a008a008a021201d301d301d3017f017f009700970097005d005d0077007700860086007700860086008600860087020c01d001d001d0017e017e009600960096005c005c0076007600850085007600850085008500850088020701d201c101c1017d01770096009400940058005c007100710088007d00750082008400820084008501ef01cf01bd01bd017c01760095009200920054005b0070007000870073007400810083008100830086020201c001c001b20175017500930093009200570057006b00700086007c0070007c008600800080008301e001bc01bc01af0174017400910091008f00530053006a006f0085006d006f006d0085007f007f008401ea01bf01bf01ad017b017100920092008e0049005b0065006e0086007c006e0086007c007e00800081017a01bb01bb0170017a0170008500850082003d005a0063006d0085006d006d0085006d005a007f008201e701b101b101ac0173016f00910091008d004800560064006a0084007b006a0084007b007a0082007f017201ae01ae016e0172016e008300830080003c00520062006900830069006900830069005200810080017901ab01ab01ab0179016d008200820082002f005a006100610082007a00610082007a0082007a005a01d101d1016c016c016c016c0095008600860054005400540054008600860073007c007c007c007c007301be01be016a0166016a0166009100840082004700530047005300840082006d007d007a007a007b006d01b001b001640164016401640090008000800046004600460046008000800069007c00790079007c006901aa0168016801620161016100800080007e00450045002e0052007c007c0052007c007c007900790060015f015f015f015d015f015d007b007b007a002d0044002d0044007b007a0044007b007a007a00780044015c015c015c015c015c015c007900790079002c002c002c002c00790079002c0079007900790079002c020001cd01cd0191015b015b00940094008c00580058008800670071007100670071007100750075007601fc01ca01ca018e015a015a00930093008b00570057008700660070007000660070007000740074007701fb01ba01ba01900159015700920092008b0055005700860065006e00700065006e007000770073007401ec01b601b6018d0158015600910091008a0051005600850064006d006f0064006d006f00760072007501ce016b016b018f0155015500850085008a00510051007d004f006d006d004f006d006d007500750072018c01540154018c01540154007400740089004c004c0073004c006c006c004c006c006c00740074007301cc01cc01a901530153014300920086007700490054008600490077005400650065006b006e0070007001c901b901a30152014f014200910085007600480051008400470075005300630064006a006d0071006f01b501b5019f014e014e0141009000830074004600500083004600740050006200620069006c0070007001b801b80197015101510140008f0082007500430053008200430075005300610061006a0071006d006d01b4016901650150014d013f00830081007400420050007c003b00730052004e006000690070006e006c014c014c013e014c014c013e006f006d00720039004b006d00390072004b004b004b0068006f006d006d01a801a801a8013d013d013d008400840071004700470084004700710047004700470071006a006a006a01a201a20196013c013c013a00830080007000420046008000420070004600450045006e006b00690069019e01630163013b01390139007f007f006f00410041007b003a006d0044003a0044006d006a006a006801380138013801380138013800690069006c0038003800690038006c003800380038006c00690069006901c701c7018b018b01370137008e00770077004900490077007700490049005f0065006500650065006601c401c40188018801360136008d00760076004800480076007600480048005e0064006400640064006701a701a7018a014b01350131008200750071004300470075007100430047003f0067004f00610063006401a101a10187014701340130008000740070004200460074007000420046003e0066004c006000620065019d019d014a014a012f012f00810070007000420042007000700042004200310065004e004e00650062019a019a01460146012e012e007f006f006f00410041006f006f0041004100300064004b004b0064006301950195014901490133012d007e006e006e00400045006e006e00400045002b0065004e0065004e006001600160014501450132012c007a006d006d00370044006d006d00370044002a0064004b0064004b00610185018501850185012b012b006700670067003f003f00670067003f003f0067003f003f003f003f005e0182018201820182012a012a006600660066003e003e00660066003e003e0066003e003e003e003e005f0211012901290129012900df00880088008800880021005800580058005c00580058005c0058005c005c0206012801270127012700de00870086008600860020005400540054005d00570057005b0057005b005b01e9012601260123012300dd0085008500820082001e004f00530053005c00530053005c0056005a005a0178012201220122011f00dc008100810081007e0016004e004e0052005b004e0052005b0052005b005900db011e011e011e011e00db005a005a005a005a000a004d004d004d005a004d004d005a004d005a005a01ff01270127010f010f00da00860086007700770020005d00490049005400490049005400550057005701fa01250125010e010d00d90084008400760075001f005c00470048005300470048005300510058005601e601210121010c010c00d80080008000740074001d005b004600460052004600460052004c0057005701f9010d010d010d010d00d70075007500750075001f005800430043005100430043005100580051005101cb0126011d0109010900d60085007d00710071001e005c003d003d005800470047004f00510053005301b70124011b0108010500d50083007c0070006e001c005b003b003c005700450046004e0050005400520167012001170104010400d4007f007a006d006d0015005a003a003a005600440044004d004b0053005301c8010c010b0107010700d30074007300700070001d0057003b003b005500420042004c00540050005001b3010601030106010300d2006f006d006f006d001b00530035003a0051003a0041004b00530051004b0189011c011c00fb00fb00d100730073006500650018005b003b003b0054003b003b0054004c004e004e0148011a011a00fa00f700d0006d006d006300610012005a0037003a00530037003a0053004b004f004d00cf0116011600f600f600cf00520052004e004e00090059003600360052003600360052004a004e004e0186010a010a00f900f900ce007200720064006400170056003900390051003900390051004f004b004b01440102010200f800f500cd006c006c0062006000110052003400380050003400380050004e004c004a00cc00f400f400f400f400cc004b004b004b004b0008004d00330033004b00330033004b004d004b004b01c601230109010900ef00cb0082007100710067001e00580058002f003d003f0043004700430047004801c301210107010700ee00ca0080007000700066001d00570057002e003c003e0042004600420046004901a6011b0108010100ed00c9007c0070006b0065001c00570054002e003b0031003b004900420045004601a00119010600ff00ec00c8007b006f006a0064001b00560053002d003a003000390048004100440047019401150100010000e900c7007a006a006a0061001900530053002d00370029003a0047003a00470044015e011300fe00fe00e800c60079006900690060001400520052002c003600280038004600380046004501a50105010500ed00ed00c5006e006e00650065001c00550049002b003b002b0049003b004000420042019c010300ff00ec00eb00c4006d006a00640063001b00510048002a003900290047003a003700430041019900fd00fd00ea00ea00c30069006900620062001a0050004600280038002800460038003400420042019300e900e900e900e900c2006100610061006100190043004300250037002500430037004300370037018400fb00fb00fb00e100c1006500650065005f001800490049002b00310049002b0031002b0031003e018100f900f900f900e000c0006400640064005e001700480048002a00300048002a0030002a0030003f0122012200f300f300bf00bf0081005400540049001600540054001600490031003b003b003b003b003c0120012000f200f200be00be007f005300530048001500530053001500480030003a003a003a003a003d011a010400f200e700bd00b9006d0053004f0047001500510047001200430029003d003500370039003a011800fe00f100e500bc00b800690052004e0046001400500045001000420028003c003400360038003b0102010200e600e600b700b7006c0046004c00420011004c0046001100420027003b00340034003b003800fc00fc00e400e400b600b600680044004b0041000f004b0044000f00410026003a00330033003a0039011400e800e500e500bb00b50060004e004e0045001400420042000e00400024003b0034003b00340036011200ba00e300e300ba00b40044004d004d00440013003a003a000700370023003a0033003a0033003700f100f100f100b300b300b300500050003b003b00100050003b0010003b0010003b003b00340034003400f000e400e400b200b200b0004b004b003a003a000f00410039000d0037000d0039003700350033003300e200e200b100b100af00af004a003800380036000c00380038000c003600060034003400340034003200ae00ae00ae00ae00ae00ae00330033003300330005003300330005003300050033003300330033003300fa00fa00e700e700ad00ad006300470047003f0012004700470012003f003d0029002900290029003000f800f800e600e600ac00ac006200460046003e0011004600460011003e003c00280028002800280031011f011f00bf00bf00bf00a9007e00490049004900160049004900490016002b002b002e002b002e002e0117011700be00bd00bd00a8007a0048004700470015004800470047001500290029002f002a002d002d0113011300bc00bc00bb00a700790046004600450014004600460045001400270028002e0028002e002c0111011100ba00ba00ba00a600780044004400440013004400440044001300260026002d0026002d002d00f700f700b900b900ad00a5006100430043003f001200430043003f0012002f0025002900250029002a00f500f500b700b700ac00a4006000420042003e001100420042003e0011002e0024002800240028002b00e500e500b800b300ab00a300450042003b003100100042003b00310010002e000e002b00240027002800e400e400b600b200aa00a200440041003a0030000f0041003a0030000f002d000d002a00230026002900b200b200b200b200a100a1002d003900390029000d003900390029000d002d000d0029000d0029002600b100b100b100b100a000a0002c003800380028000c003800380028000c002c000c0028000c0028002700b500b500b500a300a3009f00400040002b002b000e0040002b002b000e002b002b000e00220024002400b000b000b000a200a1009e00370037002a0029000d0037002a0029000d002a0029000d000b0025002300af00af00af00a000a0009d0036003600280028000c003600280028000c00280028000c000400240024009e009e009e009e009e009c0025002500250025000b002500250025000b00250025000b0025000b000b0210005d005d005d005d005d005d005d005d005d005d002000200020002000200020002000200020002001fe005c005c005800580058005c005c0058005800580021001e001e001e001e001e001e001f001f001f01f800570057005700570055005700570057005700550020001c001c001d001c001c001d0020001d001d01c5005b0054005400490049005b005400540049004900200020001600160018001c001c001c001c001d01c20056005100510048004800560051005100480048001f001f001500150017001b001b001b001b001e01a40053005300470047004300530053004700470043001f001e001200150012001e00150019001b001b019b0050004600460042004200500046004600420042001d001d001100110010001c00140014001c001a01980041004100410041004100410041004100410041001b001b000f000f000f001b000f000f001b001b01920045004500450045004000450045004500450040001c001c000e0014000e001c0014001c001400140183004f004f004f003f003f004f004f004f003f003f001e001e00120012001e001200120012001200170180004c004c004c003e003e004c004c004c003e003e001d001d00110011001d00110011001100110018011e005a003d003d003d002f005a003d003d003d002f001e001e001e000a00120012001500120015001501160052003c003b003b002e0052003c003b003b002e001d001c001c000900100010001600110014001401120044003a003a0037002d0044003a003a0037002d001b001b00190007000d000f0015000f001500130110002c003600360036002c002c003600360036002c0014001400140003000c000c0014000c0014001400f6004e003b003b0031002b004e003b003b0031002b001c001c001800090016000e0010000e0010001100f4004b003900390030002a004b003900390030002a001b001b001700080015000d000f000d000f001200e3003a003a003500290029003a003a003500290029001b001500120007001500070012000d000d000f00e20038003800340028002800380038003400280028001a001400110006001400060011000c000c001000b400370037002900290025003700370029002900250019001200120007001200120007000b000d000d00af003400340028002700240034003400280027002400140011001000060011001000060004000e000c00ae00330033002600260023003300330026002600230013000f000f0005000f000f00050002000d000d009d0024002400240024002200240024002400240022000e000e000e0004000e000e0004000e00040004005900590016001600160016005900160016001600160016001600160016000900090009000900090009004d004d0015001500120012004d00150015001200120015001500120012000a00070007000700070008004a004a0011001100110011004a0011001100110011001100110011001100090006000600060006000900360036001400100010000e0036001400100010000e001400100010000e00090009000300040006000600330033000f000f000d000d0033000f000f000d000d000f000f000d000d00080007000200020007000500320032000c000c000c000c0032000c000c000c000c000c000c000c000c00060006000100010006000600230023000d000d000d000b0023000d000d000d000b000d000d000d000b000700070002000700020002001300130013000700070007001300130007000700070013000700070007000700070007000200020002000c000c000c000600060004000c000c000600060004000c000600060004000600060004000300010001000500050005000500020002000500050005000200020005000500020002000500020002000200020000000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  permTab := 0x65432100645321006435210064325100643215006432105046532100463521004632510046321500463210504365210043625100436215004362105043265100432615004326105043216500432160504321065065432100654321006534210065324100653214006532104056432100563421005632410056321400563210406543210065423100654213006542103065243100652413006524103065214300652140306521043043652100645321006435210065324100653214006532104046532100463521005632410056321400563210406543210032654100326514003265104032564100325614003256104065432100654320106543021021654300645321006435210064215300642135006532104046532100463521004621530046213500563210406521430021645300216435003265104021465300214635003256104065432100321065403210564064532100654321006543210065423100654213006542103065432100654321006542310065421300654210306453210064523100645213006452103065432100654312006543102065413200654130206541032062543100652431006435210064325100654213006542103065432100563421005632410065421300654210305364210053624100645213006452103065432100654321006543201065423100654230106543210060543210650432106435210064325100643105206431025065432100563421005632410056310420563102405364210053624100536104205361024065410320210645302106435021046530210463506543210031265400321654006435210064325100643215006542103065432100251643004623510046231500654210302156430042635100426315006452103065431200654321002106543032165400210654302106453064532100563421006534210065423100654213006542103056432100654321005624310056241300562410306543210065432100654312006543102056342100563412005634102065432100654320106543021064532100561432006534210065324100653214006542103056432100654132005623410056231400562410306543210064523100645213006543102046253100462513005634102065432100654321006543120031206540560432106534210064305210643125006431205056432100654032104603521046132500461320506543210021506430536124005361204012056430351624003516204065432010654321003210654053624100563421006534210063524100654213006542103046532100645231005623410056241300562410305264310065432100526143005261403065432100654321006543201064523100645230106543210053624100563421006534210063524100654213006542103046532100645032105623410056230410562301405264310065430210526034105260314065432100563412005634102053614200536140206543210052634100462513006435120063524100653214006542103046532100645231005623410036251400562401304265310056341200526134005261403025164300654321002516043065432100654321005634120041625030461523006435120063415020653214006351204046532100536140204623501036251400562310404265310056341200526134003261504004265310645230102506134020516430654321006543210010325460130526406435120063415020643205106340215046532100315062404623501036140520360412504265310035160420306145203160425003165420536140201306245010326540563412006543210021436500241635006435120063415200643215006542103046532100426153004623510036142500562401304265310046251300316245005260413013265400645231002506143065432100205164300215463032546100352641006435210063425100654213006542103046532100536241003624510056241300562410303265410056342100526143005261403065432100251643002516403021546300215460306543210032546100352641006435210063425100654213006542103046532100536241003624510056241300562410303265410056342100526143005261403065432100251643002516403021546300215460306543210043652100463521006435210065423100654213006542103046532100645321005624310056241300562410306543210052643100526413005264103025463100254613002546103065432100654320106543021043652100463521006435210065423100654213006542103046532100645321005624310056241300562410306543210052643100526413005264103025463100254613002546103065432100654321006543120043652100463521006435210064305210654213006542103046532100645321004603521056241300562410306543210040635210526413005264103004365210254613002546103065432010654321003210654054632100564321006543210065423100654213006542103065432100564321005642310056421300564210305463210054623100546213005462103065432100654312006543102065413200654130206541032054632100564321006543210065423100654213006542103065432100564321005642310056421300564210305463210054623100546213005462103065432100654321006543201065423100654230106543210054632100564321006543210065423100654103206541023065432100564321005642310056410320564102305463210054623100546103205461023065410320654312006543102065413200654130206543210054632100564321006543210065423100654213006542103065432100564321005642310056421300564210305463210054623100546213005462103065431200654321002106543065432100654321006543120010265430120654306543210065423010654213006541203021065430564321005642301056421300564120305463210054623010546213005461203065431200654230102106534021056430654321006543210010265430120654306543210065423010654203106540213021065430564321005642301056420310564021305463210054623010546203105460213065410320654130202106435021046530654312006543210021365400231654006543210065423100654213006542103032165400564321005642310056421300564210305463210054623100546213005462103065421300654231002106543065432100210564302105463063542100653421006543210065432100654312006543102065432100653421006543210065431200654310206354210064532100645312006453102064352100643512006435102065432100654320106543021061543200651432006541320064325100643215006543102065432100653421006543210065431200654310206354210064532100645312006453102064352100643512006435102065432100654321006543120060543210650432106540321064325100643215006432105065432100653421006543210065431200654310206354210064532100645312006453102064352100643512006435102065432010654321006543210030216540320165403210654064325100643215006432105065432100653421002310654023105640231054606354210021306540213056402130546021036540210356402103546065431020654312006543210063542100652431006542310065324100654312006543102065432100653421006543210065432100654320106354210065432100654321006543201065342100653421006534201065432100654320106543210063542100650432106540321065324100653214006532104065432100653421006543021056213400562130406354210065432100645312006453102065342100643512006435102065432100654320106543210062543100561342005631420064325100653214006543102056423100562431006543210036215400562140306354210065432100654321006543201065342100653421006534201065432100654321006543210024106530460253104620531064325100643215006532104056423100562431006543120036104520562140306354210025406310645312006543201025046310643512006534201065432100231065406543210025106430250164302510643064325100653214006532104056423100562431006543210036105420361052406354210015406320654321006543201015046320653421006534201065432010654321002310654062541300652431006541320065324100635214006543102065432100653421006453120065431200654320106354120064532100654321006453021065342100635412006543210065432100654321006453120061542300561340206540321064325010635214006532104056423100653421006453120056213400362150406354120052614300654320106453012065342100635412006534201065432100654321006543210030512640350162406540321064325010634205106432105046513200653421006453021046203510361042506354120042605310654320103160245065342100635412006435102013206540645312006543210041623500461253006541320064325100634215006543102046513200653421006453120036214500654320106354120032615400654321006453021065342100635412006543210065432100654321006453120014206530251064302510643064325100634215006532104046513200562431006453120036204510361052406354120013506420654321005261043015046320024356106543210065432100654321001320654061540320651430206541320065324100635214006325104065432100653420106354021065431200653410206354021064532100653420106354012064352010634502106543210065432100653420106354021041623500461253006541320064325100634215006325104046513200653420106354021036214500653410206354021032615400653420106354012052164030512604306543210065432100654321006453120003216540250163402510643064325100634215006324105046513200461530206354021036204510360241506354021013506420653420104062135013056240103546206543210065342010654321000321654052634100562341006542310064325100654312006543102046523100653421006453210065432100654320106354210065432100645321006453201065432100654321006543201065432100654320106543210052634100562341006540321064325100654213006542103046523100653421006453210056214300562140306354210065432100526143005261403065432100654321006543201025406310254061306543210024516300254163002541630064325100654213006543102046523100562431006453210036215400562140305264310065432100326154005261403015436200654321006543201065432100154063202540631052634100562341006542310064325100632514006543102046523100653421006354210065432100654320106354210065342100645321006453201052164300654321006435021065432100654321006543210061543200651432006541320064325100632405106543102046523100653421006345120056123400654320106354210064351200516234006453201052164300654321003216054004326510654321006543210024516030254160302541603064325010632514006542103046523010562431006354210056214300362150405264310065342100526143003261504014356020654320106435012015406320654321006543210023506140253061402540613064325010632405106432105046523010562431006354210056214300362051405264310065342100526143003260514014356020254061303106245003216540654321006543210023516400253164002541630064325100632415006543102046523100562431006354210036215400562140305264310065342100326154005261403013256400654321006435021065432100154063200432651023546100253461002543610064325100654312006543102046523100462531006354210056214300562140304265310065342100526143005261403065432100521643005216403015436200154360206543210023546100253461002543610064325100654312006543102046523100462531006354210056214300562140304265310065342100526143005261403065432100521643005216403015436200154360206543210063542100561243005621430065324100653214006543102056413200561432006543120065432100561043206354210065432100654312006543210065342100653412006534210036215400562143005621340062541030561243005620431065324100653214006352104056413200561432006543021065432010561032406354102065432100654312006543210065342100653412006543210036215400654321006543120032514060460153205620431064325010653214006342105046503210561432006453012065432010361042506354102032615040654312005621430056124300653412006543210036105420654321005621430062541030560243105620431065324100653214006243105056413200561432006354012063541020561032404265103064532010645302106534210064352010643502106543210036215400654321006543120021543060460153204610532064325010653214006243105046503210460532106354012063541020361042504265103032615040645302106534210032165040643502106543210036105420654321001054326043625100561243005621430064325100653214006543102046513200561432006453210065432100561043206354210065432100654321006543210056214300654321006543210036215400562143005621430043625100561243005621430064325100653214006325104046513200561432006453210065432010561042306354201065342100654321006453201056124300653412006543210036215400562143006543210043625100560234105620431064325100653214006324015046513200561432006534021065432010360124506354201065341200654312006453201056124300321605405621430036205410462053106543210052634100561234005621430064325100642315006543102046513200461523006534120065432100561043206354210065341200654312006543210065342100654321006534120036215400562143005612340042615030462153005620431064325100653214006352104046503210561432006453201064532010561042305164302065432100516043206543210056214300654321006453201036215400326150406543210032605140362054105620431064325100653214006352104046503210561432006453102052614030361024505164302065431200316025405621430056214300654321006453201025306410235061406543210051624030561234005621430064325100642315006352104046503210461523006453201064532010561042305164302065341200516034206543210065342100654321006543210036215400326150406543210040613250460235104601352064325100642305106342015046503210461523006453102064532010361024505164302056123400316025405612340065342100654321003216054015034620235061406543210051623040561234005621430064325100642315006243105046503210460523106345012063541020561032404065213064350210516034206534120051064320645320106543210036215400326150403216054032615400362154005621430064325100643215006543102046513200561432006453120064532100561043205164320065431200654321005160432065432100654312006543210024316500654321006543120032605410362054102540613064325010643215006542103046513200561432005261340052614300361052405164320056213400562143003160524015436020562134006543210014306520654321003620541032615400362154005621430064325100643215006325104046513200561432006453120064532100561043205164320065431200654321005160432065432100654312006543210024316500654321006543120032605410362054102540613064325010643215006324105046513200561432006453120052614300361052405164320065431200562143003160524013256040654312006543210014306520654321003620541023546100253461002543610064325100643215006543102046513200461532006354210052614300561043204165320065342100562143005160432065432100654321006543210014326500154360205621430023546100253461002543610064325100643215006325104046513200460532106354210051624300561043204065321065342100561243005160432065432100510643206543210014326500132560406543210023546100253461001543620064325100643205106325104046513200460532106354210051624300361025404065321065342100561243003160254065431200310625405621430004326510132560406543210013546200153462001543620064325100643215006543102046513200461532006354120063542100561043204165320065341200653421005160432065431200654321005106432014326500154360201543062054632100564321006543210065432100654312006543102065432100654321006543210065431200654310206453210064532100645312006453102065432100654312006543102065432100654320106543021054632100564321006541320065423100654213006543102065432100654321005642310056421300654310206453210054623100546213006453102065432100654312006543102065432100654321006543120054632100564321006540321065423100654213006542103065432100654321005642310056421300564210306453210054623100546213005462103065432100654312006543102065432010654321006543210021306540231065406540321065423100654213006542103065432100654321005642310056421300564210306453210054623100546213005462103065432100654312006543102065431020654312006543210063542100653421006543210065432100654312006543102064352100653421006543210065431200654310206354210064532100645312006453102065432100654321006543201065432100654320106543210063542100653421006543210065432100654312006543102064352100653421006543210065431200654310206354210064532100645312006453102065430210654312006543102065432100654320106543210062453100642531006542310063245100654312006543102064352100653421005642310065431200654310206354210054623100645312006453102065432100654321006543201065432100654321006543210051364200531642006541320063245100654213006543102064352100653421005642310056421300654310206354210054623100546213006453102065431200310645206543201065432100654321006543210020156430210564302105643063245100654312006543102064352100653421001504632065431200654310206354210010546320645312006453102065432100310654203106524065432010654321006543210020136540210365402103654063245100654213006542103021036540653421001302654056421300564210306354210010326540546213005462103065432100210465302104635065432010654321006543210051264300521643006543210063254100632514006543102064352100541632006543210065431200654310205146320064532100645312006453102065431200654321005106432065432100654321006543120050264310520643106543210063254100632514006543102052164300541632006543210065431200654310205146320064532100645312006453102065431200654320103106524031065420654321006543210030165420310654206543210063254100632514006543102052164300541632006543210065431200654310205146320064532100645312006453102065430210654320102106435021046530654312006543210031265400321654006543210063254100632514006543102032165400541632006543210065431200654310205146320064532100645312006453102065431200654321003106542065432100310654203106452054632100564231005642310065423100654312006543102065432100564321006543210056413200564130206453210046523100654321006543201065432100654321006543201056423100564230106543210054632100564231005640321065423100654213006542103065432100564321006543021056412300564120306453210046523100546213005462103065432100654321006543201056423100564230106543210054632100564231005642310065423100654312006543102065342100563421006543120056412300564130206453210046523100645312006543201065432100654321006543210065432100654321006543210063541200564231005641320065423100654213006543102064351200563421006543021056412300564120306354120046523100546213006453102065432100654321006543210065432100654321006543210054632100563240105641302065324010654312006542103065342100563421006543120056412300564130206453210046523010645312004651302065432100564230106543201056423100654321006543210054632100563240105640312065324010654213006542103065342100563421006543021056412300564120306453210046523010546213004561203065432100564230106543201056423100654321006543210054632100563241005641320065324100654213006543102065342100563421006543120056412300564130206453210046523100546213006543201065432100564231006543210065432100564231006543210021054630463152005641320065324100632415006543102064351200563421006543120036214500564130206354120036514200105436206543201032065410564231006543210065432100564231006543210051260430564231005642310065423100654312006543102064350210563421006543021056412300564120305146032046523100645312006453102051064320654320106543210065432100654320106543210031260540321605405642310065423100632504106325014032160540563421006543021056412300564120305146032046523100645312006453102031062540654320106543210065432100654320106543210050261430563241005641320065324100632415006543102064350210563421006543021056412300564120305146032046523100546213006453102031065420564231006543210065432100654321006543210030162540310625405641320065324100410526306325014031062540563421003106254036214500564120305146032046523100103526406453102021064530564231006543210065432100210436506543210030162540251064305640321065324100632415006324105052160430563421006543021036214500362140505146032015406320546213005462103021065430564230105642310065432010654321002104365054632100563241005642310065324100654312006543102065342100563421006543210056413200564130206453210046523100654321006543201065432100654321006543201056423100564230106543210054632100563241005642310065324100654312006543102065342100563421006543210056413200564130206453210046523100654321006543201065432100654321006543201056423100564230106543210051264300563241005642310064235100654312006543102064352100462531006543210056413200564130205146320046523100654321006543201065432100654321005106432065432100654321006543210051264300520643105642310064235100632514006543102052164300462531006543120056412300564130205146320046523100645312006543201065432100654321003106254032065410654321006543210042065310251460305642301064235010654312006543102052164300462531006543210056413200564130205146320015436020654321005642301065432100564230103106524013056420654321006543210031065420240561305642301064235010632514006543102042065310462531006543210056413200362150405146320015436020654321005642301065432100564230102106435012046530654321006543210032165400231564005642310064235100632514006543102032165400462531006543210036215400564130205146320015436200654321006543201065432100564231003106542065432100130564203206541054621300564231004651320065423100645213006543102065432100564321006453120046512300564130205463120045613200654321005461032065432100645312006543210046513200564231005462130054621300564231004651320065423100645213006543102065432100564321006453021046512300564120305463120045613200654320105461023065432100645312006543210046513200654321006453120054621300563240104650321065324010645213006542103065342010563420106453021046512300564120305463120045613200654320105461023065432100645312005642310046513200654321006543210043610520463150204650321065324010635204106324105064351020563420106453021036502410362140505364021035604210654320103261045065432100645312004651320046513200645312006543210054621300563241004651320065324100645213006543102065342100563421006453120046512300564130205463120045613200654321005461032065432100654321006543210056423100564231006543210054621300563241004651320065324100645213006543102065342100563421006453120046512300564130205463120045613200654321005461032054621300645312006543210046513200564231006543210054621300563241004651320065324100645213006543102064352010462530106453120046512300564130205364120045613200654320105461023065432100510643206543210056423100654321006543210054621300563241004651320065324100645213006543102064352010462530106453021046512300564120305364120045613200654320105461023064531200301625406543210056423100654321006543210032165040231560404651320064235010645213006325104032165040462530106453120046512300362150405364120035614200654320105461023065432100310652405642310013056240654321006543210032065140230561404650321064235010645213004105326032065140462530106453021046512300140352605364120035614200320651403261045065432100210643505642310012046350654321006543210053621400563241004651320065324100635214006543102064352100462531006453120046512300564130204265130045613200654321005461032064531200654321005106432065432100654321006453120042065310251460304651320064235010635214006543102052164300462531006453120046512300564130204265130035614200654321005461032064531200564231003106524013056420654321006543210030164520310654204651320064235010624305106543102052164300462531006453120036512400564130204265130035614200654321005461032054621300564231002106435002146530645312006543210021354600231564004651320064235100624315006543102032165400462531006453120026413500564130204265130024615300654321005461032054621300564231003106542065432100130564201035462054632100563421005643210065432100654312006543102065342100654321005643210056431200564310206543210065432100654312006543102065342100653412006534102065432100654320106543021054632100563421005643210065432100654312006543102065342100654321005643210056431200564310206543210065432100654312006543102065342100653412006534102065432100654321006543120054632100563421005643210065432100654312006543102065342100654321005643210056431200564310206543210065432100654312006543102065342100653412006534102065432010654321006543210021306540563421005643210065432100654312006543102065342100654321005643210056431200564310206543210065432100654312006543102065342100653412006534102065431020654312006543210054623100563421004653210065432100654312006543102065342100645321005643210056431200564310205463210065432100546132005461302065432100654321006543201065432100654320106543210054623100563421004653210065432100654312006543102065342100645321005643210056431200564310205463210065430210546123005461203065432100653412006534102065432100654320106543210054623100563421004562310064523100654312006543102065342100546231004652310056431200564310205463210065432100546132005461302065432100654321006543201065432100654321006543210054623100563421004562310064523100654312006543102065342100546231004652310056431200564310205463210065431200546123005461302065432100653412006543201065432100654321006543210043605210563421004562310064523100654312006543102065342100546231004652310056431200564310205463210065432100546132005461302010546320654321006543201065432010654321006543210021306540563421004562310064523100654312006543102065342100546231004652310056431200564310205463210065432100546132005461302010326540654321006543201065432010654321006543210054623100463512004653210065432100653412006543102064351200645321005643210056341200564310204365210065341200546123005461302054163200654321005416032065432100654321006534120054623010463512004653210065432100653412006543102064351200645321005643210056341200564310204365210065341200546123005461302054163200654320105416023065432100654321006543210054623010463512004653210065432100653412006543102064351200645321005643210056341200564310204365210065340210546123005461203054163200654320105416023065432100653412006543210054623100463512004653210065432100653412006543102064351200645321005643210056341200564310204365210065341200546123005461302054163200654321005416032065432100654321006534120043605210463512004562310064523100653412006543102064351200546231004652310056341200564310204365210065341200546123005461302032165400654321005416032065432100654321006543210010326540452613004562310064523100642513006543102054261300546231004652310046251300564310204365210065341200104256305461302010246530654321005416032065432100653412006543210054623100463521004653210065432100654312006543102064352100645321005643210056431200564310204365210065342100546132005461302065432100541632005416302065432100654320106543210054623100463521004653210065432100654312006543102064352100645321005643210056431200564310204365210065342100546132005461302065432100541632005416302065432100654320106543210021546300452631004562310062435100654312006543102054263100546231002643510056431200564310204365210065342100546132005461302065432100541632005416302065432100105463206543210021546300452631004562310062435100654312006543102054263100546231002643510056431200564310204365210065342100546132005461302065432100541632005416302065432100103265406543210043652100463521004653210065432100654312006543102064352100645321005643210056431200564310206543210054632100546312005463102054362100543612005436102065432100654320106543021043652100463521004653210065432100654312006543102064352100645321005643210056431200564310206543210054632100546312005463102054362100543612005436102065432100654321006543120043652100463521004653210065432100654312006543102064352100645321005643210056431200564310206543210054632100546312005463102054362100543612005436102065432010654321006543210043652100463521004653210065432100654312006543102064352100645321005643210056431200564310206543210054632100546312005463102054362100543612005436102065431020654312006543210062543100652431006542310065432100654321006543201065432100653421006532410065432100654320106354210063524100645321006453201063254100643521006435201064325100643250106543210060543210650432106540321065430210643215006432105065432100653421006532410065432100654320106354210063524100645321006453201063254100643521006435201064325100643250106543210062543100651432006541320065431200653214006543201065432100653421006532410065432100654321006354210063524100654321006543210063254100653421006534210065324100653241006543210061543200650432106540321065430210643215006532104065432100653421006532410065432100654321006354210063524100654321006543210063254100653421006534210065324100653241006543210061543020651432006540321065430210653214006352104065432100653421006532410064532010654320106354201063524010645321006543210063254100653421006354201065324100635240106543210060543120650432106540321065430210643215006342105065432100653421006532410064532010654320106354201063524010645321006543210063254100653421006354201065324100635240106543210061543200651432006541320065431200643215006543201065432100653421006532410064532100654321006354210063524100654321006453210063254100654321006543210065423100654231006543210061543200651432006540321065430210643215006542103065432100653421006532410064532100654321006354210063524100654321006453210063254100654321006543210065423100654231006543210060543210650432106541320065430210643215006325104065432100653421006532410063542100654321006354210063524100653421006453210063254010643521006543210065423100654321006543210060543210650432102541063065430210643215006324105065432100653421006532410063542100654321006354210063524100653421006453210063254010132506406543210065423100654321006543210060354120630541206540321065430210643215006214305065432100653421006532410062354010652430106354210063524100632540106254301063254010643521006542310064325100654321006543210001243560021435600431265004321650643215006214305065432100653421006532410062354010150324606354210063524100632540101053246063254010132506406542310013205640654321006543210061543200651432006541320065431200643215006543201065432100653421006532410063542100654321006354210063524100653421006453210063254100654321006435210065432100654321006543210013540620153406201543062015430620643215006543102065432100653421006532410063542100153206406354210063524100653421001352064063254100654321001325064005432610654321006543210060543210650432106540321065431200643215006321504065432100653421006532410062543100654321006354210063524100652431006453210063254100654231006435210064325100654321006543210012540630152406301542063015430620643215006321405065432100653421006532410062543100153206406354210063524100652431001352064063254100654231001325064003215640654321006543210012543600152436001542360015432600643215006543201065432100653421006532410062543100654321006354210063524100652431006453210063254100654231006435210065432100643251000543261062543100650432106540321065430210653214006532104065432100653421006532410065432010654321006354210063524100654321006543201063254100653421006534201065324100653240106543210062543100360215403620154036210540653214006532104056410320561403205610432065432010654321006354210063524100654321006543201063254100653421006534201065324100653240106543210061543200560214306540321065430210643215006532104046510320653421006532410064532100654321006354210063524100654321006543210063254100654321006543210065423100654231006543210025310640362105403620154036210540643215006532104036510420561403205610432064532100654321006354210063524100654321006543210063254100153206406543210015302640654231006543210060543210560213405620143065430210643215006423105046510320461502306532410065342010654321006354210063524100653420106543201063254010653421006543210065423100652430106543210014320650361204503621054036210540643215006423105036510420361502405610432065342010654321006354210063524100653420101432056063254010142306506543210015302640150324606543210023540610560214305620143056210430643215006532104046510320461503205610432063542100654321006354210063524100653421006543210063254100654321006534210065432100654321001532064060543210560214305620143056210430643215006421305046510320461503204610523063542100654321006354210063524100652431006543210063254100654231006534210065324100654321001532064012543600152436001542360015432600643215006532104046510320461503204610532062543100654321006354210063524100652431006543210063254100654231006534210065432100653241000532164050621430560214306540321065430210643215006432105046510320653421006532410064532010645321006354210063524100654320106543210063254100654321006543201065423100654230106543210023410650243106502430165024310650643215006432105026510430561403205610432064532010645321005164032051604320654320106543210063254100143206501432056014302650143025606543210041620530461205306540321065430210643215006432105046510320461503206532410063542100645321004165032063524100653421006543210063254100654321006543210065432100654321001432065050621430560214305620134056210430643215006431205046510320461503204610523064523010645321004165032041605230654230106543210063254100654230106543201065423100654321000432165012543600152436001542360015432600643215006432105046510320461503204610532062543100645321004165032041605320652431006543210063254100654231006543210065432100654231000432165031620540361205403621054065430210643215006432105046510320461503206532410063542010635421004165032063524100653420106534210063254100654320106543210065432100654320101432065012543600152436001542360015432600643215006432105046510320461503204610532062543100635421004165032041605320652431006534210041065320654231006543210065432100654321000432165002543610052436100542361005432610643215006432105046510320461503204610532062543010625431004165032041605320652430106524310041065320654230106542310065432010654321000432165062543100652431006542310065432100654321006543201065432100654321006542310065432100654320106453210064523100645321006453201065432100654321006543201065423100654230106543210062543100652431006540321065430210654213006542103065432100654321006542310065432100654320106453210064523100645321006453201065432100654321006543201065423100654230106543210062543100652431006542310065431200654312006543201064352100653421006542310065432100654320106354210064523100645321006453201063254100654321006543210065432100654321006543210061453200641532006541320065430210632415006543102064352100653421006542310065432100654320106354210064523100645321006453201063254100654321006543210065432100654321006543210062543100652431006541302065431200654312006541302063254100653421006532401065432100654230106354210063524010645321006452301063254100654230106543201065423100654321006543210060354210630542106540312065430210632415006321405063254100653421006532401065432100654230106354210063524010645321006452301063254100654230106543201065423100654321006543210061354200631542006541320065431200621435006543201063254100653421006532410065432100654320106354210063524100645321006453201063254100654231006543210065432100654231006543210061354200631542006541320065431200621435006543201063254100653421006532410065432100654320106354210063524100645321006453201063254100654231006543210065432100654231006543210060453210640532106542310065430210632514006325104064352100653421006542310065432100654320106354210064523100645321006453201063254100654320106543210065432100654320106543210030261540320615406542310065430210632514006325104064352100653421006542310065432100654320106354210064523100645321006453201063254100654320106543210065432100654320106543210060354210630542106541320065430210621435006325104063254100653421006532410065432100654320106354210063524100645321006453201041065320654231006543210065432100654321006543210030162540310625406541320031062540621435006325104063254100653421006532410065432100654320106354210063524100645321006453201031065420654231006543210065432100654321006543210060354210630542106540321065430210621435006214305063254100653421006532410065432100654320106354210063524100645321006453201041065320654230106542310065432010654321006543210020143650210436502103465021043650621435006214305063254100653421006532410012043650120435606354210063524100102436501024356021065430654230106542310065432010654321006543210062354100632541006542310065432100654321006543201063254100653421006532410065432100654320106354210063524100645321006453201065432100632541006325401063245100632450106543210062354100632541006542310065432100654321006543201063254100653421006532410065432100654320106354210063524100645321006453201065432100632541006325401063245100632450106543210062543100652431006541320065431200654213006543201065432100654321006542310065432100654321006453210064523100654321006543210065432100654321006543210065423100654231006543210062543100563214005640231056420310653214006542103065432100564312005641320065432100564103206453210064523100654321006543210065432100654321006543210065423100654231006543210062543010652431006541320065430210654213006543102065342100653421006542310065432010654320106453210064523100654321006453201065432100654321006543210065423100654321006543210062543010651432005640231065430210653214006542103065342100563412006542310065432010564102306453210064523100654321006453201065432100654321006543210065423100654321006543210061354020652431006540321065430210654213006214305063254010653421006532410065432010564102306354201063524010654321006453201063254010654321006542310065423100654321006543210061354020651432006540321065430210653214006214305063254010653421006532410065432010564102306354201063524010654321006453201063254010654321006542310065423100654321006543210062543100651432005641230065431200653214006543201065342100563412006542310065432100654321006453210064523100654321006543210065432100654321006543210065432100654321006543210061453200563214005641230056420310642315006543102065342100563412005641320065432100564103206453210064523100654321006543210065432100654321006543210065432100654321006543210062543100651432005641230065431200653214006541302065243100563412006532410065432100654321006453210064523100654321006543210063254100654231006543210065423100654321006543210061453200563214005640231056420310642315006541203065243100563412005631420065432100564103206453210064523100654321006543210063254100654231006543210065423100654321006543210061354200563214005641230056421300641325006543201065243100563412005631420065432100564103206453210064523100654321006543210063254100654231006543210065432100654231006543210013054620150436201503462015043620641325006543201065243100563412005631420065432100564103206453210064523100054326106543210063254100654231006543210065432100654231006543210060453210651432005641230065430210642315006543102064352100563412006542310065432100654321006354210064523100654321006543210063254100654321006543210065432100654321006543210032160540320615405641230065430210642315006325104064352100462503106542310065432100564103206354210064523100154306206543210063254100654321006543210065432100654321006543210060354120640532105641230065430210642315006214305064253100563412006532410065432010654320106354210064523100654321006453201041065230654321006543210065432100654321006543210031062450320615405640231032061540642315006214305064253100462503106532410065432010140325606354210064523100154306206453201031065240654321006543210012043650654321006543210050162430563214005641230056421300641325006543102064253100462503105631420065432100654321006354210064523100654321006543210041065320654231006543210065432100654321006543210012053640130526401305264013052640641325006325104013052640462503105631420065432100140326506354210064523100054316206543210021064530654231006543210065432100120436506543210060354210630542105641230056421300641325006214305063254100462503104620531065432100654321006354210063524100654321006543210041065320654231006542310065432100654321001204365062354100632541006541320065431200654213006543201063254100653421006532410065432100654321006354210063524100654321006543210065432100654321006543210065423100654231006543210062354100631542006541320065431200653214006543201063254100653421006532410065432100654321006354210063524100654321006543210065432100654321006543210065423100654231006543210061354020631540206541320065431200654213006215403063254010653421006532410063254010654320106245301063524100654321006453201065432100632541006543210063245100632540106543210061354020630541206541320065430210653214006215304063254010653421006532410063254010654320106245301063524100654321006453201065432100632541006543210063245100632540106543210061354200631542006541320065431200642315006543201063254100653421006532410063254100654321006245310063524100654321006543210065432100654321006325410063254100632541006543210051264300631542005641230065431200642315006543201063254100462513006532410063254100654321006245310063524100654321006543210065432100654321006325410063254100632541006543210054621030564213006540321065430210654213006452103065432100654321006542310064532010465102306453201064523010456103206543210065432100654321006453201065423100645230106543210054621030564213004650132046510320654213006452103065432100564312005641320064532010365102405463102054613020356104206543210065432100654321006453201065423100645230106543210062543010563214005640231065430210653214006452103065342100563412006542310064532010465102306453201064523010456103206543210065432100654321006543210065432100654321006543210054621030463205104650132056420310642315006452103065342100563412005641320064532010365102405463102064523010246105306543210065432100654321006543210065432100654321006543210061534020651432006450312065430210653214006351204065342100563412006542310064523010465012306453201053614020456103206543210065432100645230106453201065423100654321006543210043602150463205104560123046510320642315006241305065342100563412005641320064523010264013505463102053614020246105306543210065432100645230106453201065423100654321006543210062543010563214005640231056420310641325006452103065243100563412005631420064532010465102306453201064523010456103206543210063254100654231006543210065432100654231006543210013054620150436201502463015042630641325006452103065243100563412005631420064532010365102406453201064523010045216306543210063254100654231006543210065432100654231006543210061543020651432004650132065430210653214006352104064352100563412006542310064532010465102305364102064523010456103206543210063254100645320106543210065432100645320106543210021350460231506404650132065430210642315006243105064352100462503106542310064532010264103504265013064523010246105306543210063254100645320106543210065432100645320106543210060453120563214005640231065430210641325006352104064253100563412005631420064532010465102305364102064523010456103206543210041065320654231006543210065432100654321006543210012053640130526400314265013052640641325006243105013052640462503105631420064532010153204604265013064523010035216406543210021064530654231006543210065432100021436506543210060354120630542106540321065430210641325006143205063254100563412005631420064532010465102305364102053614020456103206543210041065320645230106542310064532010654321000214365062354010632541006540321065430210654213006452103063254100653421006532410064532010465102306354201063524010456103206543210065432100654321006453201065423100645230106543210062354010632541004650132046510320654213006452103063254100653421006532410064532010365102406354201063524010356104206543210065432100654321006453201065423100645230106543210061354200631542006540321065430210642315006452103063254100653421006532410062354100465102306354201063524010456103206543210065432100654321006325410063254100654321006543210061354200631542004650132056420310642315006452103063254100563412006532410062354100365102406354201063524010246105306543210065432100654321006325410063254100654321006543210060345120630542106450312065430210642315006241305063254100653421006532410062345010465012306245310063524010456103206325410065432100645230104016523041056320654321006543210050246130520643105460213056420310642315006241305063254100653421006532410062345010264013506245310063524010246105306325410065432100645230102016435021046530654321006543210035621400365214004651230046521300654213006543201065432100564312005641320064532100465103205463120054613200654321004561032065432100654321006543210065423100654231006543210034610520364105204650231046520310643215006542103065432100564312005641320064532100365104205463120054613200654321003561042065432100654321006543210065423100654231006543210035621400365214004651230046520310654213006543102065432100564312005641320064532100465103205463120054613200654321004561032065432100654321006543210065423100654321006543210034610520364105203650142046520310643215006542103065432100564312005641320064532100365104205463120054613200654321003561042065432100154306206543210065423100654321006543210035621400365214004650231046520310654213006214305065432100564312005641320064532100465103205463120054613200654321004561032065432100654321006542310065423100654321006543210034610520364105203650142036510420643215006214305065432100564312005641320064532100365104205463120054613200654321003561042065432100154306206542310015403620654321006543210034621500364215004651230046521300643215006543201065432100564312005641320064532100465103205463120054613200654321004561032065432100654321006543210065432100654321006543210014530620154306201543062015430620643215006543102065432100564312005641320064532100264105305463120054613200654321002461053065432100654321001543062005432610654321006543210034621500364215004651230046521300643215006541302065432100564312005641320064532100465103205463120054613200654321004561032065432100654231006543210065423100654321006543210014530620154306201542063015430620643215006541203065432100564312005641320064532100264105305463120054613200654321002461053065432100654231001543062005413620654321006543210014532600154326001542360015432600643215006543201065432100564312005641320064532100465103205463120054613200654321004561032065432100654231006543210065432100654231000543261034621500364215003652140046520310643215006543102064352100563412005641320064532100465103205364120054613200654321004561032063254100654321006543210065432100654321001543062034621500364215004651230046520310643215006214305064352100563412005641320064532100465103205364120054613200654321004561032041065230654321006543210065432100654321001543062014532600154326001542360015432600643215006543102064352100462503105641320064532100465103204265031054613200654321004561032041065320654231006543210065432100654321000543162014532600154326001542360015432600643215006214305063254100462503104620531064532100465103204265031042605310654321004561032041065320654231006542310065432100654321000214365062354100632541004651230046521300654213006543201063254100653421006532410064532100465103206354210063524100654321004561032065432100654321006543210065423100654231006543210034610520364105204650231046520310643215006543201063254100564312005641320064532100365104205463120054613200654321003561042065432100654321006543210065423100654231006543210061354020631540204651230046521300654213006215403063254010653421006532410064532100465103206354210063524100654321004561032065432100632541006543210065423100654321006543210060354120630541204650231046520310643215006215304063254010653421006532410064532100365104206354210063524100654321003561042065432100510643206543210065423100654321006543210041265030421650304651230046521300654213006215403063254010653421006532410062354010465103206354210063524100632540104561032065432100410652306542310041056230654321006543210040265130420651304650231046520310643215006214305063254010653421006532410062354010365104206354210063524100632540103561042065432100310652406542310031056240654321006543210061354200631542004651230046521300643215006543201063254100563412006532410064532100465103205364120063524100654321004561032065432100654321006325410065432100654321006543210014530620154306201543062015430620643215006543201063254100462513005641320064532100264105304265130054613200654321002461053065432100654321005106432005432610654321006543210060354210630542104651230046521300643215006214503063254100563412006532410062354100465103205364120063524100632541004561032065432100654231004106523041056320654321006543210014530620154306201543062015430620643215006214503063254100462513006532410062354100264105304265130063524100632541002461053065432100654231003106524002145630654321006543210012354600132546001542360015432600643215006543201063254100462513004621530062354100465103204265130042615300632541004561032065432100654231004106532065432100410563200543261062543100564103205640132056410320654213006542103065432100564302105640321065432010654321006453210064523100465103204651023065432100654321006543201065423100654230105641032062543100563104205640132056410320653214006542103065342100563402105640321065432010654321006453210064523100465103204651023065432100654321006543210056410320654321005641032062543100562104305640123056410320653214006531204065243100563402105630412065423010654321006453210064523010465103204650123065432100654230106543201065423100654321005641032050261430562104305640132056410320653214006532104065342100461503205640321065432010654321006453210064523100465103204651023065432100654320106543210065432100654320105641032014053620562104305640132056410320641325006532104065243100461503205630421065432010654321006453210064523100465103204651023041065320654231005641032065432100654321001403265013054620562104305640132056410320641325006413205065243100461503204610532065432010654321006453210064523100465103204651023041065320654230106542310065432010654321001403265062354100564103205640132056410320654213006542103063254100563402105630421065432010654321006354210063524100465103204651023065432100654321006543201065423100654230106543210062354100362105405640132056410320653214006532104063254100563402105630421065432010654321006354210063524100365104203651024056410320654321006543201065423100654230106543210061354200563104205640132056410320653214006542103063254100563402105630421063254100654321006245310063524100465103204651023065432100654321006543210065432100654321006543210051264300362105405640132056410320642315006532104063254100462503105630421063254100654321006245310063524100264105303651024056410320654321006543210056410320654321006543210060354210562104305640123056410320653214006531204063254100563402105630412063245010632541006245310062435010465103204650123065432100654230104106523041056320654321006543210040165320362105403620145036210540642315006421305063254100462503104620513063245010632541006245310062435010264105302640135056410320654230102106435021046530654321006543210032165400563104205640132056410320621435006542103063254100462503104620531063254100632541006245310062435100465103204651023056410320654231004106532065432100410563205641032050164320510643205640132056410320653214006532104063254100461503205630421063254010632541005046321063524100465103204651023065432100654320106543210041065320410652306543210031062540310625403621054036210540642315006423105051064320261504305630421063254010632541005046321063524100264105302641035056410320654320106543210021064530210643506543210062543100563421005643210065432100654321006543201065342100654321006543210065432100654320106543210065432100654321006543201065342100653421006534201065432100654320106543210062543100563421005643210065430210654312006543102065342100654321006543210056431200564310206543210065432100654321006543201065342100653421006534201065432100654320106543210062543100652431006542310065432100654321006543201065243100654231006532410065432100654320106543210064523100654321006543201064253100653421006534201065432100654321006543210062543100652431006542310065431200654312006543201065243100654231006532410056431200654320106543210064523100654321006543201064253100653421006534201065432100654321006543210060435210652431006542310065432100654321006543201065243100654231006532410065432100654320106543210064523100654321006543201064253100653421006534201065432010654321006543210030216540652431006542310065432100654321006543201065243100654231006532410065432100654320106543210064523100654321006543201064253100653421006534201065432010654321006543210062543100563421005643210065431200654312006543201065342100645321006543210056431200654320106453210064523100654321006543210065342100654321006543210065432100654321006543210054621300563421004562130065430210645213006543102065342100645321006543210056431200564310205463120064523100654321006543210065342100654321006543210065432100654321006543210062543100563421006542310065431200654312006543201065342100645231006542310056431200654320106453210064523100654320106543201065342100654321006534201065432100654321006543210062543100563421006451320065430210645213006543102065342100645231006542310056431200564310206453210064523100654320106543201065342100654321006534201065432100654321006543210062543100563421006451320065431200645213006543201065342100645231006542310056431200654320106453210064523100654321006543210065342100654321006543210065432100654321006543210053612400563421005461230065431200624135006543201065342100645231006542310056431200654320105463120053614200654321006543210065342100654321006543210065432100654321006543210061534200652431006451320065431200635124006543201065243100645231006532410056431200654320106453210053614200654321006543210064253100654321006543210065432100654321006543210030216540652431006451320065431200624135006543201065243100645231006532410056431200654320106453210053614200654321006543210064253100654321006543210065432100654321006543210062543100563420105643210065430210654312006534102064352010645321006543210056431200563410206354210064523100653420106543201064253010653421006543210065432100653420106543210062543100463510204653120065430210654312006534102064352010645321006543210056431200563410204365021064523100653420106543201064253010653421006543210065432100653420106543210062543100563420106451320065430210645213006534102064352010645231006542310056431200563410206354210064523100653420106543201064253010653421006543210065432100654321006543210062543100563420105461230065430210624135006534102064352010645231006542310056431200563410205364120064523100653420106543201064253010653421006543210065432100654321006543210062543100641530206451320065430210645213006425103064253010645231006532410056431200563410206354210053614200653420106543201053164020653421006543210065342010654321006543210030216540641530206451320065430210624135006214305064253010645231006532410056431200563410206354210053614200653420106543201053164020653421006543210065342010654321006543210062543100463512004653120065431200654312006543201064352100645321006543210056431200654320104365120064523100653421006543210064253100654321006534210065432100654321006543210061543200452613004562130065430210624315006543102064352100645321006543210056431200564310204365120064523100653421006543210064253100654321006534210065432100654321006543210062543100463512004653120065431200654312006543201064352100645321006543210056431200654320104365120064523100653421006543210064253100654321006534210065432100654321006543210061543200452613004562130065430210624315006543102064352100645321006543210056431200564310204365120064523100653421006543210064253100654321006534210065432100654321006543210061543200452613004562130065431200614325006543201064352100645321006543210056431200654320104365120064523100653421006543210064253100654321006534210065432100654321006543210010543620014536200154362010543620614325006543201064352100645321006543210005432610654320104365120053614200653421006543210053164200654321006534210065432100654321006543210061543200541623005461230065431200614325006543201064253100645231006532410056431200654320104365120053614200653421006543210053164200654321006534210065432100654321006543210010325640102356401032564010325640614325006543201064253100645231006532410005432610654320104365120042605310653421006543210042065310654321006534210065432100654321006543210054610320563421004561032054610320645213006452103065342100645321006543210056431200564310205463021054603210654320106543210065342100654321006543201065432100654320106543210032610540563421004561032054610320645213006452103065342100546103206543210046520310465201305463021054603210654320106543210065342100654321006543201065432100654320106543210054610320563421005460132054610320645213006452103065342100645231006542310046520310564310205463021053604210654320106543210065342100654321006543201065432100654321006543210032601540563421005460132054610320635124006452103065342100546013206542310046520310465201305463021053604210654320106543210065342100654321006543201065432100654321006543210052601430563421005460132054610320635124006351204065342100645231006542310046520310465201305463021041605320654320106543210065342100654321006543201065432010654321006543210032601540124036503260154054610320635124006351204065342100546013206542310035610420356102405463021021605430654320106543210065342100654321006543201065432010654321006543210054610320463512004561032054610320645213006452103064352100645321006543210056431200564310204365021054603210653421006543210064253100654321006543210065432100654321006543210032610540463512004561032054610320635214006452103064352100546103206543210036520410465201304365021054603210653421006543210064253100654321006543210065432100654321006543210054610320463512004561032054610320645213006452103064352100645321006543210056431200564310204365021053604120654320106543210064253100654320106543201065432100654321006543210032610540463512004561032054610320635214006351204064352100546103206543210036520410465201304365021053604120654320106543210064253100654320106543201065432100654321006543210053610420452613004561032054610320614325006452103064352100546103206543210046520310564310204365021053604210653421006543210064253100654321006543210065432100654321006543210032610540015326402361054032610540614325006452103064352100546103206543210005431620465201304365021053604210653421006543210064253100654321006543210065432100654321006543210053610420452613005460132054610320614325006452103064352100645231006542310046520310564310204365021041605320653421006543210053164200654321006543210065432100654321006543210010423650014236501042365010423650614325006351204010423650104236506542310004521630356102404365021021605430653421006543210042065310654321001043265065432100654321006543210054610320451603204561032054610320645213006452103064352100645321006543210056431200564310204365021054603210653420106534210054063210654320106543210065432100654320106543210032610540231605402361054054610320624315006243105054160320546103206543210026430510264301504365021054603210653420106534210054063210654320106543210065432100654320106543210053610420451603204561032054610320614325006452103064352100645321006543210056431200564310204365021053604210653420106534210053064210654320106543210065432100654321006543210010432650013426500143265010432650614325006243105010342650104326506543210005431620264301504365021053604210653420106534210053064210654320106543210065432100104326506543210052610430451603204561032054610320614325006143205064352100645321006543210056431200564310204365021041605320653420106534210041065320654320106543210065432010654321001043265053624100563421006452310065432100654321006543201065342100645231006542310065432100654320106453210065432100645231006452301065432100654321006543201064523100645230106543210053624100563421006452310065432100654321006543201065342100645231006542310065432100654320106453210065432100645231006452301065432100654321006543201064523100645230106543210062534100563421006452310065432100654321006543201064352100645231006542310065432100654320106354210065342100645231006452301064253100654321006543210065432100654321006543210062534100563421006452310065341200653412006543201064352100645231006542310056341200654320106354210065342100645231006452301064253100654321006543210065432100654321006543210062534010652431006452301065432100654321006452301064253100635240106532401065432100654320106354210065342100645231006452301063254100645230106543201064523100654321006543210062534010652431006452301065432100654321006452301064253100635240106532401065432100654320106354210065342100645231006452301063254100645230106543201064523100654321006543210062534100652431006452310065432100654321006543201064253100635241006532410065432100654320106354210065342100645231006452301063254100645231006543210065432100645231006543210061435200641532006351420065341200621435006543201064253100635241006532410056341200654320106354210065342100536142006452301063254100645231006543210065432100645231006543210054160320451603206452310054160320642513006425103064352100645231006542310056341200563410205346021065342100645231006452301054063210654320106543210065432100654320106543210032160540451603206452310054160320642513006425103064352100645231006542310056341200563410205346021065342100645231006452301054063210654320106543210065432100654320106543210054160320540613206452310054160320642513006425103064253100635241006532410056341200563410205346021065342100645231006452301053064210645231006543210065432100654321006543210032061540540613206452310054160320631524006425103064253100635241006532410046250310563410205346021065342100645231006452301042065310645231006543210065432100654321006543210050416320540613205140632054160320631524006315204064253100635241005430621056341200563410205346021065342100536142005361402041065320645230106452310065432010654321006543210030216540320615405140632054160320621435006214305064253100635241005430621046250310462501305346021065342100426053104260513021065430645230106452310065432010654321006543210062435100642531006452310065432100654321006543201063254100635241006532410065432100654320106354210065342100645231006452301065432100642531006425301062435100624350106543210062435100642531006452310065432100654321006543201063254100635241006532410065432100654320106354210065342100645231006452301065432100642531006425301062435100624350106543210043652100463521004653210065432100654321006543201064352100645321006543210065432100654320106543210064532100645321006453201064352100643521006435201065432100654320106543210043652100463521004653210065430210654312006543102064352100645321006543210056431200564310206543210064532100546312005463102064352100543612005436102065432100654320106543210043652100463521004653210065432100654321006543201064352100645321006543210065432100654320106543210064532100645321006453201064352100643521006435201065432100654321006543210043652100463521004653210065431200654312006543201064352100645321006543210056431200654320106543210064532100546312006453201064352100543612006435201065432100654321006543210043652100463521004653210065432100654321006543201064352100645321006543210065432100654320106543210064532100645321006453201064352100643521006435201065432010654321006543210043652100463521004653210065432100654321006543201064352100645321006543210065432100654320106543210064532100645321006453201064352100643521006435201065432010654321006543210062543100563412005643120056431200654312006543201065342100654321005643210065432100564302106543210065432100564312006543210065342100563412006534210065432100654321005643120062543010563412005643120056431200654312006543201065243100654231005632410065432010564301206543210065432100564312006543210065342100563412006534210065432100654321006543210062543010562413005642130056430210653214006543102065243100654231005632410065432010564301206543210065432100564312006543210065342100563412006534210065432100564312006543210062543100562413005642130056431200653214006543201065243100654231005632410065432100564302106543210065432100564312006543210065342100563412006534210065432100654321005643120060435210562413005642130056431200653214006543201065243100654231005632410065432100564302106543210065432100564312006543210065342100563412006534210065432100654321006543210032106540562413005642130056431200653214006543201065243100654231005632410065432100564302106543210065432100564312006543210065342100563412006534210065432100564312006543210054621030563412005643120056430210654312006543102065342100654321005643210065432010564301206543210065432100564312006543210065342100563412006543210065432100654321005643120054621030563412005643120056430210654312006543102065342100645230105642310065432010564301206453201064523010564312006543210065342100563412006543210065432100654321006543210054621030563412004652031056430210654213006543102065342100645230105642310065432010564301205463102064523010465203106543210065342100563412006543210065432100564312006543210054621030562413005642130056430210653214006543102065243100654231005632410065432010564301206543210064523010465203106543210065342100563412006543210065432100654321005643120061534020562413005642130056430210653214006543102065243100654231005632410065432010564301206543210064523010465203106543210065342100563412006543210065432100654321006543210021305460562413005642130056430210653214006241305065243100654231005632410065432010264103506543210053614020356104206543210065342100563412006543210065432100564312006543210062543010463502104653021056430210654312006543102064352010645320105643210065432010564301204365102065432100564312006534210065342100563412006543210065432100654321005643120053621040463502104653021056430210654312006143205064352010645320105643210065432010564301204365102064523010564312006534210064253010563412006543210065432100654321006543210010543260463502104653021056430210654312006143205064352010645320105643210065432010164302504365102064523010465203106534210064253010462503106543210065432100564312006543210062543010562413005642130056430210653214006543102065243100654231005632410065432010564301204365102065432100564312006534210065342100563412006543210065432100654321005643120061543020562413005642130056430210653214006143205064253010645230105632410065432010564301204365102064523010564312006534210064253010563412006543210065432100654321006543210010325460462503104652031056430210653214006143205064253010645230105632410065432010164302504365102053614020356104206534210053164020351604206543210065432100564312006543210053624100563412005643120056431200654312006543201065342100645231005642310065432100564302106453210065432100654321006543210065432100654321006543210065432100654321006543210053624100563412005642130056431200654213006543201065342100645231005642310065432100564302106453210056431200465213006543210065432100563412006543210065432100654321006543210053624010563412005643120056431200654312006543201065243100645231005632410064523010564301206453210065432100645231006452301065432100654321006543210065432100654321006543210053624010563412005642130056431200654213006543201065243100645231005632410064523010564301206453210065432100546132006452301065432100654321006543210065432100654321006543210053624100563412005642130056431200654213006543201065243100645231005632410064523100564302106453210065432100546132006452301065432100654321006543210065432100654321006543210043615200562413005642130056431200653214006543201065243100645231004631520064523100564302106453210056431200456123006452301065432100563412006543210065432100654321006543210041506320563412005642130056431200654213006543201063425100635241004631520064523100564302106453210065432100546132006452301050436210654321006543210065432100654321006543210041506320562413005140632056431200653214006241503063425100635241004631520064523100564302106453210065432100546132005361402050436210654321006543210065432100654321006543210053624100563412005643120056431200654312006543201065342100645231005642310065432010563401206453210065342100654321006543210065342100563412006543210065432100654321006543210053624100563412005643120056340210654312006534102065342100645231005642310065432010563401206453210056341200564312006543210065342100563412006543210065432100654321006543210062534010563412005643120056431200654312006543201064253010635240105632410065432010563401206354201065342100654321006452301063254010563412006543210065432100654321006543210062534010563412005643120056340210654312006534102064253010635240105632410065432010563401206354201065342100654321006452301063254010563412006543210065432100654321006543210053624100563412005642130056431200654213006543201065243100645231005632410064523100563401206453210065342100546132006543210064253010563412006543210065432100654321006543210053624100562413005642130056431200653214006543201065243100645231005632410064523100563401206453210056341200456123006543210064253010462503106543210065432100654321006543210041506320563412005642130056431200654213006543201063425100635241004631520064523010563401206453210065342100546132006452301050346120563412006543210065432100654321006543210041506320562413005140632056431200653214006132504063425100635241004631520064523010563401206453210065342100546132005361402040256130462503106543210065432100654321006543210053624100462513005643120056341200652413006543201065342100645231005642310065432100563402106453210056341200564312006543210065342100654321005634120065432100654321005634120053624010462513005643120056341200652413006543201065243100645231005632410065432100563402106453210056341200564312006543210064253100654321005634120065432100654321006543210053624010462513005642130056341200652314006543201065243100645231005632410065432100563402106453210056341200465213006543210064253100654321005634120065432100563412006543210053624100462513005642130056341200652314006543201065243100645231005632410065432100563402106453210056341200465213006543210064253100654321005634120065432100654321005634120041506320462513005642130056341200641325006543201063425100635241004631520064523100563402106453210056341200456123006452301050346210654321005634120065432100654321006543210021306540362514001504362046251300641325006543201051406320635241004631520064523100563402106453210056341200045236106452301040256310654321004625031065432100563412006543210062435100563412005643120056431200654312006543201063254100635241005632410065432100564302106354210065342100654321006543210065432100653421006534210065432100654321006543210062435100563412005643120056431200654312006543201063254100635241005632410065432100564302106354210065342100654321006543210065432100653421006534210065432100654321006543210051436020563412005643120056431200654312006143502062345010624350104632510062435010564301206354210065342100645231006352401065432100642531006325401050436210654321006543210051436020563412005643120056431200654312006143502062345010624350104632510062435010564301206354210065342100645231006352401065432100642531006325401050436210654321006543210051436200563412005643120056431200654312006543201062345100624351004632510062435100564302106354210065342100645231006452301065432100642531006425301065432100504362106543210051436200562413005642130056431200653214006543201062345100624351004632510062435100564302106354210065342100546132006452301065432100541632006425301065432100504362106543210053614020563412005461302056431200654312006451302065342100645230105642310064523010564301205463201065432100546032106543210065432100654321006543210064523010645230106543210053614020563412005460312056430210654213006451203065342100546130205642310064523010465201305463201056431200456023106543210065432100654321006543210064523010645230106543210053614020563412005461302056430210654312006451203064352010645230105642310064523010564301205364201065432100546032106543210065432100654321006543210065432100645230106543210053614020463502105461302056430210654312006451203064352010546130205642310064523010164302504365102056431200456023106543210065432100563412006543210065432100645230106543210053614020563412005460312056430210654213006451203065243100645230105632410064523010564301205364201065432100546032106543210065432100654321006452301065432100645230106543210053614020563412005460312056430210654213006451203065243100546130205632410064523010164302505364201056431200146035206543210065432100563412006452301065432100536140206543210053614020462513005461302056341200652413006451302065342100645230105642310064523010564301205463201056341200456023106543210065342100654321006543210065432100654321006543210053614020462513005460312056340210652314006451203065342100645230105642310064523010564301205463201056341200456023105634120065342100654321005634120065432100654321006543210042615030462513005361402056341200652413006251403065342100536140205642310064523010564301205463201056341200546032106543210065342100645230106543210064523010654321006543210042615030462513005360412056340210652314006251304065342100536140205642310064523010465201305463201056341200456023106543210065342100645230106543210064523010654321006543210053614020462513005460312056341200652314006451302065243100645230105632410064523010564301205463201056341200456023106543210064253100645230106543210065432100645230106543210043605120362514005460312056341200641325006451302065243100645230104631520064523010564301205463201056341200146035205634120064253100645230105634120065432100645230106543210053614020462503105461302046250310652413006451203045160320645230105642310064523010461502304365102056341200456023105634120054063210654321006543210065432100654321005634120042615030462503105361402046250310652413006251304045160320536140205642310064523010461502304365102056341200546032105634120053064120645230106543210065432100654321006543210032615040351604205361402046250310652413006142305035160420536140205642310064523010162403504365102046250310356014205634120053064120645230106543210065432100563412006543210053614020462503105460312046250310652314006451203045061320645230105632410064523010461502304365102056341200456023105634120054063210654321006543210065432100654321005634120042605130462503104260513046250310652314006251304045061320536140204631520053614020461502304365102056341200416053205634120041065320645230106452301065432100654321006543210010325460130526402041635024061530641325006142305002143650315062404631520042605130162403504365102035160420126045304625031021065430536140206452301065432100563412006543210053614020563412005461302056431200654312006451302063254100635240105632410064523010564301205364201065342100546032106543210065432100653421006543210064523010635240106543210053614020563412005461302056431200654312006451302063254100635240105632410064523010465201305364201065342100456023106543210065432100653421006543210064523010635240106543210053614020541630205461302056431200654312006451302063254010635240105632410064523010564301204365201065342100546032106534210065432100540632106543210065432100624350106543210053614020541630205461302056430210654312006451203063254010635240105632410064523010164302504365201065342100456023106534210065432100450623106543210065432100624350106543210051436200541630205461302056431200654312006451302062345100624351004632510062435100564301204365201065342100546032106425301065432100540632106452301065432100504361206543210051436200541630205461302056431200654312006451302062345100624351004632510062435100164302504365201065342100146035206425301065432100140635206452301065432100104362506543210053614200563412004561230046521300654213006543201065342100546132005642310064523100564302105463210056431200654321005460321065432100564312006543210054613200645231004652130053614200563412004561230046521300654213006543201065342100546132005642310064523100564302105463210056431200654321005460321065432100564312006543210054613200654321005643120053614200563412004561230046521300654213006543201065342100546132005642310064523100564302105463210056431200654321005460321065432100564312006452310054613200654321006543210053614200563412004561230046521300654213006543201065342100546132005642310064523100564302105463210056431200654321005460321065432100564312005461320054613200564312006543210053614200563412004561230046521300654213006543201063254100635241005632410064523100564302105364210065342100654321005460321065432100654321006543210064523100645231006543210053614200563412004561230046521300654213006543201063254100546132005632410064523100465203105364210056431200654321004560231046521300564312006543210054613200645231006543210053614200541630204561230046521300654213006415302063254010635241005632410064523100564302104365210065342100653421005460321065432100540632106543210064523100654321006543210053614200541630204561230046521300654213006415302063254010635241005632410064523100564302104365210065342100653421004560231056431200450623106543210064523100654321006543210041256030421650304561230046521300654213006215403063254010635241004632510062345010563401204365210065342100632540105360412065432100540632106452310050436210654321006543210041256030421650304561230046521300654213006215403063254010635241004632510062345010563401204365210065342100632540105360412065432100540632106452310050436210654321006543210053614200451623004561230046521300653214006543201063254100635241005632410064523100564302104365210056341200653421005460321056431200654321005406321065432100654321005643120051436020451623004561230046521300653214006143502063254100635241004632510062435010564302104365210056341200642531005460321056431200645231005406321050436210654321006543210050436120362514003652140026430510643215006143502063254100635241004632510062435010164305204365210046251300642531005460321046521300645231005406321010436520564312006543210021436500241635002461350026431500643215006543201042165300426153004632510062435100564302104365210046251300642531005460321046521300645231005406321065432100504362100543261043652100463512004653120056431200654312006543201064352100645321005643210065432100564302106543210064532100465312006543210064352100463512006534210065432100654321005643120043652100463512004653120056431200654312006543201064352100645321005643210065432010564301206543210064532100465312006453201064352100463512006435201065432100654321006543210043652100463512004653120056430210654312006543102064352100645321005643210065432010564301206543210064532100465312005463102064352100463512005436102065432100564312006543210043652100463512004653120056431200654312006543201064352100645321005643210065432100564302106543210064532100465312006543210064352100463512006534210065432100654321005643120043652100463512004653120056431200654312006543201064352100645321005643210065432100564302106543210064532100465312006543210064352100463512006534210065432100654321006543210043652100463512004653120056431200654312006543201064352100645321005643210065432100564302106543210064532100465312006543210064352100463512006534210065432100564312006543210043651020463512004653021046530210654312006453102064352100645320105643210064532010465301206543210054632010456302106543210064352100463512004365102065432100645320104653021043651020463512004653021046530210654312006453102064352100645320105643210064532010465301206543210054632010456302106543210064352100463512004365102065432100654321005643120043651020463512004653021046530210654312006453102064352100645320105643210064532010465301206543210054632010456302106543210064352100463512004365102064532010654321006543210043651020463512004653021046530210654312006453102064352100645320105643210064532010465301206543210054632010456302106543210064352100463512004365102054631020564312006543210062543100562431005642310056432100654321006543201065243100654231006543210056432100564320106543210065423100654321006543201065243100653421006534201065324100653240106543210062543100562431005642310056432100654321006543201065243100654231006543210056432100564320106543210065423100654321006543201065243100653421006534201065324100653240106543210054621300562431005642310056432100654321006543201065243100654231006543210056432100564320106543210065423100654321006543210065243100654321006543210065423100654231006543210054621300562431005642310056432100654321006543201065243100654231006543210056432100564320106543210065423100654321006543210065243100654321006543210065423100654231006543210054621300562430105642310056432100654321006534201065243010654231006543210056432100563420106543210065423100653420106543201065243010653421006543210065423100652430106543210054621300562430105642310056432100654321006534201065243010654231006543210056432100563420106543210065423100653420106543201065243010653421006543210065423100652430106543210062543100562431005642310056432100654321006543201065243100654231006543210056432100564320106543210065423100653421006543210065243100654321006534210065432100654321006543210054621300562431005642310056432100654321006543201065243100654231006543210056432100564320104365120065423100653421006543210065243100654321006534210065432100654321006543210062543100562431005642310056432100654321006532401065243100654231006543210056432100563240106543210065423100652431006543210065243100654231006534210065324100654321006543210062543100562431005642310056432100654321006532401065243100654231006543210056432100563240106543210065423100652431006543210065243100654231006534210065324100654321006543210062543100562431005642310056432100654321006543201065243100654231006543210056432100564320106543210065423100652431006543210065243100654231006534210065432100653241006543210010543620562431005642310056432100614325006543201065243100654231006543210016432500564320104365120043615200652431006543210043165200654231006534210065432100653241006543210054610320562431005642310056432100654321006543201065243100654231006543210056432100564320105463021054603210654320106543210065243100654321006543201065423100654230106543210032610540562431005642310056432100654321006543201065243100654231006543210056432100564320105463021054603210654320106543210065243100654321006543201065423100654230106543210054610320562431005642310056432100654321006543201065243100654231006543210056432100564320104365021054603210653421006543210065243100654321006543210065432100654321006543210032610540562431005642310056432100654321006543201065243100654231006543210056432100564320104365021054603210653421006543210065243100654321006543210065432100654321006543210054610320562431005642301056432100654321006542301065243100654230106543210056432100564230104365021043605120654230106543210065243100654230106543201065423100654321006543210032610540562431005642301056432100654321006542301065243100654230106543210056432100564230104365021043605120654230106543210065243100654230106543201065423100654321006543210054610320562431005642310056432100654321006543201065243100654231006543210056432100564320104365021043605210652431006543210065243100654231006543210065432100654231006543210032610540562431005642310056432100614325006543201065243100654231006543210016432500564320104365021043605210652431006543210065243100654231006543210065432100654231006543210054610320562431005642310056432100654321006543201065243100654231006543210056432100564320104365021054603210653420106534210054063210654320106543210065432100654320106543210032610540562431005642310056432100654321006543201065243100654231006543210056432100564320104365021054603210653420106534210054063210654320106543210065432100654320106543210054610320562431005642310056432100654321006543201065243100654231006543210056432100564320104365021043605210652431006534210043065210654231006543210065432100654321006543210010432650562431005642310056432100614325006543201065243100654231006543210016432500564320104365021043605210652431006534210043065210654231006543210065432100654321006543210054610320562431005642310056432100654321006543201065243100654231006543210056432100564320104365021043605210652430106524310043065210654230106542310065432010654321006543210010432650012436500142365001432650614325006143205010243650104236501043265016432500164320504365021043605210652430106524310043065210654230106542310065432010654321006543210043652100463521004653210056432100654321006543201064352100645321006543210056432100564320106543210065432100654321006543201065342100653421006534201065432100654320106543210043652100463521004653210056432100654321006543201064352100645321006543210056432100564320106543210065432100654321006543201065342100653421006534201065432100654320106543210043652100562431005642310056432100654321006543201065243100654231006543210056432100564320106532410065423100654321006543201065243100653421006534201065432100654321006543210043652100562431005642310056432100654321006543201065243100654231006543210056432100564320106532410065423100654321006543201065243100653421006534201065432100654321006543210054106320562431005642310056432100654321006543201065243100654231006543210056432100564320106532410054306210654321006543201054036210653421006534201065432010654321006543210032106540562431005642310056432100654321006543201065243100654231006543210056432100564320106532410054306210654321006543201054036210653421006534201065432010654321006543210043651200463521004653210046532100654321006543201064352100645321006453210056432100564320106543210054632100654321005463021065342100654321006543210065432100654321006543210043651200463521004653210045631200645312006543201064352100645321005463120046531200564320106543210054632100654321005463021065342100436512006543210065432100654321006543210043651200463521004653210046532100654321006543201064352100645321006453210056432100564320106542310054623100654320105463012065342100654321006534201065432100654321006543210043651200463521004653210046532100654321006543201064352100645321006453210056432100564320106542310054623100654320105463012065342100654321006534201065432100654321006543210043651200463521004653210046532100654321006543201064352100645321006453210056432100564320106542310054623100654321005463021065342100654321006543210065432100654321006543210043651200463521004653210045631200645312006543201064352100645321005463120046531200564320106542310054623100654321005463021065342100436512006543210065432100654321006543210043651200562431004653210046532100654321006543201065243100645321006453210056432100564320106532410043615200654321005463021054036210654321006543210065432100654321006543210043651200562431004653210046532100654321006543201065243100645321006453210056432100564320106532410043615200654321005463021054036210654321006543210065432100654321006543210043650210463520104653210036542100654321006534201064352010645321006354210056432100563420106543210054632100653420104365012054362010435602106543210065432100653420106543210043650210463520104653210034650210645312006435102064352010645321004365021046531200463510206543210054632100653420104365012054362010435602106543210065432100653420106543210043650210463520104653210036542100654321006534201064352010645321006354210056432100563420106542310054623100653420104365012054362010435602106543210065432100654321006543210043650210463520104653210035641200645312006534201064352010645321005364120046531200563420106542310054623100653420104365012054362010435602106543210065432100654321006543210043650210463520104653210036542100654321006534201064352010645321006354210056432100563420106532410043615200653420104365012043165020435602106543210065342010654321006543210043650210463520104653210036542100654321006534201064352010645321006354210056432100563420106532410043615200653420104365012043165020435602106543210065342010654321006543210043651200463521004653210034651200635412006543201064352100645321004365120036541200564320106543210054632100653421004365021054362100654321004356021065432100654321004365120043651200463521004653210034651200635412006543201064352100645321004365120036541200564320106543210054632100653421004365021054362100654321004356021065432100654321006543210043651200463521004653210034651200635412006543201064352100645321004365120036541200564320106543210054632100653421004365021054362100654321004356021065432100436512006543210043651200463521004653210034651200635412006543201064352100645321004365120036541200564320106543210054632100653421004365021054362100654321004356021065432100654321004365120043651200463521004653210034651200635412006543201064352100645321004365120036541200564320106532410043615200653421004365021043165200654321004356021065432100654321006543210032651400463521004653210034651200614325006543201064352100645321004365120016432500564320106532410043615200653421004365021043165200654321004356021065432100436512006543210043652100463521004652310046532100654321006543201064352100645231006453210056432100564320106542310065432100546321005463201065432100654321006543201065423100654230106543210043652100463521004652310046532100654321006543201064352100645231006453210056432100564320106542310065432100546321005463201065432100654321006543201065423100654230106543210043652100463521004652310036542100654321006543201064352100645231006354210056432100564320106542310065342100546321005463201054362100654321005436021065432100654321006543210043652100463521004652310036542100654321006543201064352100645231006354210056432100564320106542310065342100546321005463201054362100654321005436021065432100654321006543210043652100463521003652401036542100654321006542301064352100635240106354210056432100564230106532401065342100546321005462301043265100654230105436012054306210654321006543210043652100463521003652401036542100654321006542301064352100635240106354210056432100564230106532401065342100546321005462301043265100654230105436012054306210654321006543210043652100463521003652410036542100654321006543201064352100635241006354210056432100564320106532410065342100546321005463201043265100654231005436021065432100543062106543210043652100463521003652410036542100654321006543201064352100635241006354210056432100564320106532410065342100546321005463201043265100654231005436021065432100543062106543210032654100362541003652410036542100654321006543201063254100635241006354210056432100564320106532410065342100546321005463201065432100543621005436201054326100543260106543210032654100362541003652410036542100654321006543201063254100635241006354210056432100564320106532410065342100546321005463201065432100543621005436201054326100543260106543210061543200651432006541320065431200654321006543210065432100653421006532410065321400654321006354210063524100635214006453210063254100632514006435210063215400643251006432150061543200650432106540321065430210654320106532104065432100653421006532410065321400654321006354210063524100635214006543210063254100632514006534210063215400653241006532140060543210650432106540321065430210654320106432105065432100653421006532410065321400645321006354210063524100635214006543210063254100632514006543210063215400654231006542130060543210650432106540321065430210654320106432105065432100653421006532410065321400635421006354210063524100635214006534210063254100632514006543210063215400654321006543120060543210650432106540321065430210654320106432105065432100653421006532410065321400625431006354210063524100635214006524310063254100632514006542310063215400654321006543210001543260051432600541326005431260054321606432105065432100653421006532410065321400615432006354210063524100635214006514320063254100632514006541320063215400654312006543210061543200651432006541320065431200654321006543210065432100654321006542310065421300654321006453210064523100645213006453210065432100654312006543210065413200654231006542130061543200651432006541320065430210654320106543102064352100653421006542310065421300654321006354210064523100645213006453210063254100632514006543210065413200654321006543120060354210630542106540321065430210654320106214305063254100653421006532410065421300654321006354210063524100645213006453210063254100632514006542310063215400654321006543210060254310620543106540321065430210654320106104325062154300653421006532410065321400654321006354210063524100635214006453210063254100632514006541320063215400654312006543210061354200631542006541320065431200654321006543210063254100653421006532410065421300654321006354210063524100645213006453210065432100621543006325410062145300632451006543210061354200631542006541320065431200654321006543210062154300653421006532410065321400654321006354210063524100635214006453210065421300621534006325410062135400632451006543210061543200651432006540321065430210654320106542103065432100654321006542310065421300654321006453210064523100645213006543210065432100654312006543210065413200654231006542130061543200650432106540321065430210654320106532104065342100653421006542310065421300654321006453210064523100645213006543210065432100654312006543210065413200654321006543120060354210650432106540321065430210654320106413205065243100653421006532410065421300654321006453210064523100645213006543210063254100654312006542310065413200654321006543210060254310650432106540321065430210654320106403215065143200653421006532410065321400654321006453210064523100645213006543210063254100632514006541320063215400654312006543210061354200631542006540321065430210654320106542103063254100653421006532410065421300654321006354210063524100645213006543210065432100621543006543210062145300654231006543210061354200630542106540231065420310654320106531024063154200653421006532410065321400654321006354210063524100645213006543210065421300621534006543210062135400654231006543210060354210630542106540321065430210654320106423105063254100653421006532410065421300632541006245310063524100645213006543210065432100621543006543210062145300632541006543210060254310630542106540231065430210654320106413025063154200653421006532410065321400632541006245310063524100645213006543210065431200621534006543210062145300632541006543210061543200651432006540321065430210654320106542103065432100654321006542310065421300645321006453210064523100645213006543210065432100654312006543210065413200654231006542130060543210650432106540321065430210654320106432105065432100654321006542310065421300645321006453210064523100645213006543210065432100654312006543210065413200654321006543120014532060154320606540321065430210654320106432105065432100654321006542310065421300645321006453210064523100645213006543210065432100654312006542310065413200654321006543210004532160054321600541326005431260054321606432105065432100654321006542310065421300645321006453210064523100645213006543210065432100654312006541320065413200654312006543210061354200631542006540321065430210654320106542103063254100653421006532410065421300645321006354210063524100645213006543210065432100621543006543210062145300654231006543210060354210630542106540231065420310654320106431025063254100653421006532410065421300645321006354210063524100645213006543210065421300621534006543210062135400654231006543210060354210630542106540321065430210654320106432105063254100653421006532410065421300645321006354210063524100645213006543210065432100621543006543210062145300654321006543210060354210630542106540231065430210654320106432015063254100653421006532410065421300645321006354210063524100645213006543210065431200621534006543210062145300654321006543210012354060132540601542306015432060654320106432105063254100653421006532410065421300623541006354210063524100645213006325410065432100621543006542310062145300654321006543210002354160032541600542316005432160054321606432105063254100653421006532410065421300623541006354210063524100645213006325410065432100621543006542310062145300654321006543210061543200651432006541320065431200654321006543210065342100654321006543210065431200654321006543210065432100654312006543210065342100653412006534210065432100654321006543120061543200651432006541320065431200654320106543201065243100654231006532410065431200654321006543210064523100654312006543210064253100653412006534210065432100654321006543210061543200651432006541320065430210654320106543102065143200654132006532410065321400654321006543210064523100645213006543210064253100642513006534210065432100654312006543210061325400651432006541320065431200654321006543210065143200654132006532410065321400654321006543210064523100645213006543210064253100642513006534210065432100654321006543120060325410651432006541320065431200654321006543210063125400632154006532410065321400654321006543210062415300635124006543210062145300631524006534210065432100654321006543210060325410630254106320541065431200654321006210543063125400632154006532410065321400654321006543210062415300624135006543210062145300621435006534210065432100654312006543210061543200651432006541320065430210654320106543102065342100645321006543210065431200654321006453210064523100645213006543210065342100653412006543210065432100654321006543120061543200651432006450321065430210654320106452103065342100645231006542310065431200654321006453210064523100645213006543210065342100653412006543210065432100654321006543210060524310651432006450321065430210654320106140325065342100645132006542310065421300654321006453210064523100645213006543210065342100653412006543210065432100654312006543210061325400651432006541320065430210654320106543102065143200645132006532410065321400654321006453210064523100645213006543210064253100642513006543210065432100654321006543120060325410651432006450321065430210654320106351204063125400645132006532410065321400654321006453210063514200635124006543210062145300642513006543210065432100654321006543210060325410630254106230541065430210654320106120435063125400623154006532410065321400654321006453210063514200635124006543210062145300621435006543210065432100654312006543210061543200651432006541320065430210654320106543102064352100645321006543210065431200654321006354210064523100645213006534210064253100642513006543210065432100654321006543120060543210640532106450321065430210654320106143205064352100645321006543210065431200654321006354210064523100645213006534210064253100642513006543210065432100654321006543210060543210640532106450321065430210654320106043215064352100645321006543210065431200654321006354210064523100645213006534210064253100642513006543210065432100654312006543210061325400651432006541320065430210654320106543102064153200645132006532410065321400654321006354210064523100645213006534210064253100642513006543210065432100654321006543120060325410640532106450321065430210654320106143205064153200645132006532410065321400654321006354210063514200645213006534210063154200642513006543210065432100654321006543210060325410620354106230541065430210654320106021435062135400623154006532410065321400654321006354210063514200635124006534210063154200631524006543210065432100654312006543210061534200651432006451320065431200654321006543210065342100645231006542310065431200654321006453210065432100645132006452310065432100654321006543210064523100645231006543210061534200651432006451320065431200654321006543210065342100645132006542310065421300654321006453210065431200645123006452310065432100653412006543210063514200645231006543210061534200651432006451320065431200654320106543201064352100645231006542310065431200654321006354210065342100645132006452310064253100642513006543210064523100654321006543210061534200651432006451320065340210654320106534102064352100645231006542310065431200654321006354210065341200645123006452310064253100642513006543210064523100654321006543210061534200651432006451320065431200654320106543201064253100635241006532410065431200654321006354210065342100645132006452310063254100642513006452310062415300654321006543210060435210640532106350421065340210654320106104325064253100635241006532410065431200654321006354210065342100645132006452310063254100642513006452310062415300654321006543210061534200641523006451320065341200654321006543210064251300645231006542310065241300654321006354210065341200645123006452310064153200654321006425130065432100654321006534120061534200641523006451320065341200654321006543210064152300635241006532410065241300654321006354210065341200645123006452310063154200645231006425130062415300654321006543210061534200641523006451320065341200654321006543210063152400635142006532410065231400654321006354210064251300635124006452310063154200645231006425130061325400653412006543210061325400631524006351420065341200654321006543210062143500624153006532410065231400654321006354210064251300625134006452310062154300645231006425130065432100624153006214350061435200641532006451320065431200654321006543210063254100635241006532410065431200654321006354210065342100645132006452310065432100641532006425310061435200624351006543210061435200641532006451320065431200654321006543210063254100635241006532410065431200654321006354210065342100645132006452310065432100641532006425310061435200624351006543210061543200651432006541320065431200654321006543210064352100645321006543210065431200654321006543210064532100645312006453210064352100643512006435210065432100654321006543120061543200651432006541320065431200654320106543201064352100645321006543210065431200654321006543210064532100645312006453210064352100643512006435210065432100654321006543210061543200651432006541320065430210654320106543102064352100645321006543210065431200654321006543210064532100645312006453210064352100643512006435210065432100654312006543210061543200651432006541320065431200654321006543210064352100645321006543210065431200654321006543210064532100645312006453210064352100643512006435210065432100654321006543120061543200651432006541320065431200654321006543210064352100645321006543210065431200654321006543210064532100645312006453210064352100643512006435210065432100654321006543210061543200651432006541320065431200654321006543210064352100645321006543210065431200654321006543210064532100645312006453210064352100643512006435210065432100654312006543210061543200651432006541320065430210654320106543102065342100654321006543210065431200654321006543210065432100654312006543210065342100653412006534210065432100654321006543120061543200650432106540321056430120654320106532104065243100654231005632401065431200654321006543210065432100654312006543210065342100653412006534210065432100654321006543210061543200562410305642103056430120564310206532104065143200654132005632401056320410654321006543210065432100654312006543210065342100653412006534210065432100654312006543210061325400651432006541320065430210654320106543102065143200654132006532410065321400654321006543210065432100654312006543210065342100653412006534210065432100654321006543120060325410650432106540321065430210654320106532104065143200654132006532410065321400654321006543210065432100654312006543210065342100653412006534210065432100654321006543210060325410650432106540321065430210654320106210435063125400632154006532410065321400654321006543210062415300624135006543210062145300621435006534210065432100654312006543210061543200563410204652103056430120564310206542103065342100654321005643201056430210654321006543210065432100654312006543210065342100653412006543210065432100654321006543120061543200562410304652103056430120564310206532104065342100654231005642301056430210654321006543210064523100654312006543210065342100653412006543210065432100654321006543210014503260562410304652103056430120564310206430215065342100654132005642301056420310654321006543210064523100645213006543210065342100653412006543210065432100654312006543210061325400651432004652103056430120564310206542103065143200654132006532410065321400654321006543210064523100645213006543210065342100653412006543210065432100654321006543120060325410650432104652103056430120564310206431205065143200654132005632401065321400654321006543210064523100645213006543210065342100653412006543210065432100654321006543210012305460562410304652103056430120564310206430215063125400654132005632401056320410654321006543210063514200635124006543210065342100653412006543210065432100654312006543210061543200362510403652104056430120564310206532104065342100654321005643201056430210654321006543210065432100654312006534210065342100653412006543210065432100654321006543120015432060263410502643105056430120564310206432105065342100654321005643201056430210654321006543210065432100654312006534210065342100653412006543210065432100654321006543210005432160053421600543216005431260054321606432105065342100654321005643201056430210654321006543210065432100654312006534210065342100653412006543210065432100654312006543210061325400362510403652104056430120564310206532104065143200654132005643201056430210654321006543210064523100645213006534210064253100642513006543210065432100654321006543120015432060263410502643105056430120564310206432105065143200654132005632401056430210654321006543210064523100645213006534210064253100642513006543210065432100654321006543210005432160053421600543216005431260054321606432105065143200654132005632401056320410654321006543210064523100645213006534210064253100642513006543210065432100654312006543210061534200651432006451320065430210654320106543102065342100645231006542310065431200654321006453210065432100645132006543210065432100654321006543210065432100654321006543210061534200651432006450321065430210654320106542103065342100645132006542310065421300654321006453210065431200645123006543210065432100653412006543210065432100654321006543210061534200651432006450321056430120654320106542103065243100645231005632401065431200645231006453210065432100645132006452310065432100654321006543210065432100654321006543210061534200650432106450321056430120654320106532104065243100645132005632401065421300645231006453210065432100645132006452310065432100654321006543210062415300654321006543210061425300651432006351420065430210654320106543102062415300635142006532410065421300645231006453210065432100625143006452310061435200654321006543210065432100654321006543210061425300651432006350421065430210654320106542103062315400635142006532410065321400635142006453210065431200625134006452310061435200653412006543210065432100624153006543210060425310651432006240531065430210654320106542103062415300624153006532410065421300624153006453210065432100625143006452310061435200654321006543210065432100654321006241530061534200462510306451320056340120654320106524103065342100645231005642301065431200654321006453210065342100645132006543210065342100653412006543210065432100654321006543210061534200462501306450321056340120563410206523014065342100645231005642301056240310654321006453210065341200645123006543210065342100653412006543210065432100654321006543210061534200462510306450321056340120654320106523104065243100645231005632401065431200654321006453210065342100645132006543210064253100653412006543210065432100654321006543210060435210462510306450321056340120563410206403215065243100645231005632401056240310654321006453210065342100645132006543210064253100653412006543210065432100654321006543210061425300462510306351420056340120654320106524103062415300635142006532410065421300645231006453210065342100625143006452310061345200653412006543210065432100654321006543210061425300462501306350421056340120654320106523014062315400635142006532410065321400645231006453210065341200625134006452310061345200642513006543210065432100654321006543210060425310462510306240531056340120654320106413205062415300624153005632401065421300624153006453210065342100625143006452310061345200653412006543210065432100654321006543210050316420462510306240531056340120654320106403215062315400624153004631502065321400624153006453210065342100625143006452310061345200631524006241530065432100654321006543210061534200641523006451320065340210654320106543102064251300645231006542310065241300654321006354210065341200645123006543210064153200654321006534120065432100654321006534120061534200641523006450321065340210654320106542103064152300645231005632401065241300654321006354210065341200645123006543210064153200654321006534120065432100654321006543210061534200640523106450321065340210654320106532104064152300645132005632401056230410654321006354210065341200645123006543210064153200654321006534120061325400653412006543210061325400631524006351420065340210654320106543102062143500624153006532410065231400654321006354210065341200625134006543210062154300654321006534120065432100654321006534120060325410631524006240531065340210654320106542103061325400624153006532410065231400624153006354210065341200625134006452310061245300654321006534120065432100654321006132540061435200641532006451320065430210654320106543102063254100635241006532410065431200654321006354210065342100645132006543210065432100641532006534210061435200654321006543210061435200641532006451320065430210654320106543102063254100635241006532410065431200654321006354210065342100645132006543210065432100641532006534210061435200654321006543210050436120641532006451320056430120654320106543102062345100624351004632501065431200624351006354210065342100645132006452310065432100641532006425310061435200654321006543210050436120640532106450321056430120654320106410325062345100624351004632501065431200624351006354210065342100645132006452310065432100641532006425310061435200654321006543210053614020563410205460312056430120654320106542103065342100645231005642301065431200645231005463201065432100645132006543210065432100654321006543210064523100645231006543210053614020563410204561203046521030465210306542103065342100645132005642301056420310645231005463201065431200546023106543210065432100654321006543210064523100645231006543210053614020362510404561203056430120564310206532104065342100645231005642301056430210645231005463201065432100645132006543210065432100654321006543210064523100654321006543210015430260263401504561203046521030465210306432015065342100645231005642301056430210645231005463201065431200546023106543210065432100653412006543210064523100654321006543210023614050263410503561204036521040465210306432105065342100645231005642301056430210645231005463201065432100546032106543210065432100654321006452310064523100654321006543210004523160054321600452316005432160054321606432105065342100645231005642301056430210645231005463201065432100546032106543210065432100654321006452310064523100654321006543210061534200641523005460312056430120654320106542103064251300645231005642301065241300645231006354210065341200645123006543210064153200654321006543210065432100654321006543210061534200640523104561203056430120564310206532014064251300645132005642301056230410645231006354210065341200645123006534120064153200654321006534120065432100654321006543210032615040641523005460312056430120546130206351204064251300645231005642301065241300645231005463201065341200645123006543210064153200645231006543210064523100654321006543210023604150640523104561203046521030456120306340215064251300645132005642301056230410645231005463201065341200546023106543210064153200645231006543210063514200654321006543210061325400631524005460312056430120654320106542103062143500635142006532410065231400645231006354210065341200625134006543210062154300645231006543210065432100645231006543210060234510620435105460312056430120654320106431025062143500635142006532410065231400635142006354210065341200625134006534120062154300645231006534120065432100635142006543210061534200451602304561203056340120564310206532104064251300645231005642301056240310645231003465102065341200645123006534120064153200654321006543210065432100654321006534120023614050362501403561204056340120465210306432105064251300645231005642301056240310645231003465102065341200645123006534120064153200654321006543210065432100654321006543210004523160053412600543216005341260054321606432105064251300645231005642301056240310645231003465102065341200546023106534120054063210654321006543210065432100653412006543210061325400540613205460312056340120564310206532104063152400635142006532410065231400645231003465102064251300625134006534120062154300645231006543210065432100654321006534120041506230451602305360412056340120465210306432105063152400624153003641502065231400635142003465102064251300625134006534120062154300645231006452310065432100654321006543210001325460031524600351426005341260054321606432105062143500624153003641502036140520613254003465102064251300316045206315240031065420645231006351420065432100653412006543210061435200641532005460312056430120654320106542103063254100635241005632401065431200645231005364201065342100645132006543210065432100641532006543210061435200645231006543210061435200641532005460312056430120654320106542103063254100635241005632401065431200645231005364201065342100645132006543210065432100641532006543210061435200645231006543210061435200451620304561203056430120654320106532104063254100635241005632401065431200645231004365201065342100645132006534210065432100641532006543210061435200654321006543210060435210451620304561203056430120564310206432015063254100635241005632401056430210645231004365201065342100645132006534210065432100641532006543210061435200654321006543210021436050241630502461305026431050654320106432105063254100635241004632501065431200624351004365201065342100645132006425310065432100641532006452310061435200654321006543210002435160042531600452316005432160054321606432105063254100635241004632501056430210624351004365201065342100546032106425310065432100540632106452310050436210654321006543210061543200463510204653102065430210654320106543102064352100645321006543210065431200654321006543210064532100645312006543210064352100643512006534210065432100654321006543120061543200463510204653102056430120654320106543102064352100645321005643201065431200654321006543210064532100645312006543210064352100643512006534210065432100654321006543210061543200463510204653102056430120564310206543102064352100645321005643201056430210654321006543210064532100645312006543210064352100643512006534210065432100654312006543210061543200463510204653102065430210654320106543102064352100645321006543210065431200654321006543210064532100645312006543210064352100643512006534210065432100654321006543120061543200463510204653102065430210654320106543102064352100645321006543210065431200654321006543210064532100645312006543210064352100643512006534210065432100654321006543210061543200463510204653102065430210654320106543102064352100645321006543210065431200654321006543210064532100645312006543210064352100643512006534210065432100654312006543210034651020364510204653102046530120465310206543102064352100645321005643201056430210645321006543210054632010546302106543210064352100643512006543210065432100654321006543120034651020364510204652103046530120465310206542103064352100645321005643201056430210645321006543210054632010546302106543210064352100643512006543210065432100654321006543210034651020364510204652103046530120465310206430215064352100645321005643201056430210645321006543210054632010546302106543210064352100643512006543210065432100654312006543210034651020364510204653102046530120465310206543102064352100645321005643201056430210645321006543210054632010546302106543210064352100643512006543210065432100654321006543120034651020364510204652103046530120465310206542103064352100645321005643201056430210645321006543210054632010546302106543210064352100643512006543210065432100654321006543210034651020364510204652103046530120465310206430215064352100645321005643201056430210645321006543210054632010546302106543210064352100643512006543210065432100654312006543210024651030264510302654103036540120365410206543102064352100645321005643201056430210635421006543210054632010546302106534210054362010543602106543210065432100654321006543120023651040263510402653104036540120365410206432105064352100645321005643201056430210635421006543210054632010546302106534210054362010543602106543210065432100654321006543210003542160053421600543216005431260054321606432105064352100645321005643201056430210635421006543210054632010546302106534210054362010543602106543210065432100654312006543210024651030264510302654103036540120365410206543102064352100645321005643201056430210635421006543210054632010546302106534210054362010543602106543210065432100654321006543120023651040263510402653104036540120365410206432105064352100645321005643201056430210635421006543210054632010546302106534210054362010543602106543210065432100654321006543210003542160053421600543216005431260054321606432105064352100645321005643201056430210635421006543210054632010546302106534210054362010543602106543210065432100654312006543210061543200562431005642310056432100654321006543210065243100654231006543210065432100654321006543210065423100654321006543210065243100653421006534210065324100653241006543210061543200651432006541320065431200654321006543210065143200654132006543120065321400654321006543210065423100654321006543210065243100653421006534210065324100653241006543210061543200562431005642310056432100654320106543201065243100654231006543210065432100564320106543210065423100654321006543210065243100653421006543210065324100654231006543210061543200562431006541320065431200654320106543201065243100654132006543120065421300564320106543210065423100654321006543210065243100653421006543210065324100654231006543210061543200562431005642310056432100654320106543201065243100654231006543210065432100564320106543210065423100654321006534210065243100653421006543210065324100654321006543210061543200562431005642310065431200654320106543201065243100654231006543120065431200564320106543210065423100654321006534210065243100653421006543210065324100654321006543210061543200562431005642310056432100654320106543201065243100654231006543210065432100564320106543210065423100654321006524310065243100653421006542310065324100654321006543210060543210562431005642310056432100654320106043215065243100654231006543210065432100564320106543210065423100654321006524310065243100653421006542310065324100654321006543210061532400562431006541320065431200654321006543210065243100654132006543120065421300654321006543210065423100654321006543210065243100654321006543210065423100654231006543210061532400651432006541320065431200654321006543210065143200645123006452130065321400654321006453120064513200654321006543210065243100654321006543210065423100654231006543210061532400562431006541320065431200654321006543210065243100654132006543120065421300654321006543210065423100653421006543210065243100653421006543210065423100654321006543210061532400651432006541320065431200654321006543210065143200645123006543120065321400654321006453120065423100653421006543210065243100653421006543210065423100654321006543210061532400562431006541320065431200652430106524301065243100654132006543120065421300562430106543210065423100652431006543210065243100653421006542310065324100654321006543210061532400651432006541320065431200652430106524301065143200654132006543120065321400562430106543210065423100652431006543210065243100653421006542310065324100654321006543210061432500651432006541320065431200654321006543210064152300645123006543120065321400654321006354120065423100653421006543210065243100654321006534210065432100654321006543210060432510651432006541320065431200654321006543210062341500624315006243150065321400654321006354120064513200653421006543210064153200654321006534210061432500654321006543210061432500651432006541320065431200654321006543210064152300645123006543120065321400654321006354120065423100652431006543210065243100654231006534210065324100654321006543210060432510651432006541320065431200654321006543210062341500624315006243150065321400654321006354120064513200652431006543210064153200654231006534210061324500654321006543210061432500651432006541320065431200654321006543210061243500614235006143250065321400654321006354120063514200652431006543210063154200654231006534210065432100653241006143250053610420562431006541320065431200654321006543210065243100645123006452130065421300654321006453120064513200654321006543210065243100654321006543210065423100654231006543210042610530562431006450231064520310654321006251043065243100645123006452130065421300654321006453120064513200654321006543210065243100654321006543210065423100654231006543210061532400562431006541320065431200654320106543201065243100645123006452130065421300564320106453120064513200654321006543210065243100654321006543210065423100654321006543210042610530562431006450231064520310654320106251034065243100645123006452130065421300564320105364021064513200654321006543210065243100654321006543210065423100654321006543210061532400562431006541320065431200654320106451023065243100645123006452130065421300564320106453120064513200654321006543210065243100654321006542310065423100654321006543210042610530562431006450231064520310654320106042135065243100645123006452130065421300564320105364021053604210654321006543210065243100654321006542310065423100654321006543210061432500651432006450231065431200654321006543210063251400645123006452130065321400654321006354120064513200653421006543210065243100654321006543210065432100654321006543210050431620651432006450231063520410654321006251043062341500635214006352140065321400654321006354120064513200653421006543210065243100654321006543210061432500654321006543210061432500651432006541320065431200654321006543210064152300645123006452130065321400654321006354120064513200653421006543210065243100654231006543210065423100654321006543210050431620651432006450231063520410654321006251043062341500635214006352140065321400654321006354120064513200653421006543210065243100654231006543210061423500654321006543210061432500651432006450231064520310654321006451032061243500614235006143250065321400654321006354120063514200652431006543210063154200654231006543210065432100654231006143250061432500640523106450231065431200654321006543210063251400635214006452130065321400654321004365021064513200653421006534210064153200654321006543210065432100654321006543210050431620530614205360142062430510654321006132054063251400635214006243150065321400654321004265031064513200653421006534210064153200654321006543210061432500654321006543210061432500651432006541320065431200654320106543201064152300645123006452130065321400564320104365021064513200653421006534210064153200654321006543210065432100654321006543210050431620530614205360142062430510654320106032145063251400635214006243150065321400564320104265031064513200653421006534210064153200654321006543210061432500654321006543210061432500640523106450231065431200654321006543210061243500614235006143250065321400654321004365021063514200652431006534210063154200654231006543210065432100654321006143250061432500651432006541320065431200654321006543210061243500614235006143250065321400654321004365021043605210652431006524310043065210654231006542310065432100654321006143250061543200562431005642310056432100654321006543210064352100645321006543210065432100654321006543210065432100654321006543210065342100653421006534210065432100654321006543210061543200562431005642310065431200654321006543210064352100645321006543120065431200654321006543210065432100645312006543210065342100643512006534210065432100654321006543210061543200562431005642310056432100654320106543201065243100654231006543210065432100564320106532410065423100654321006543210065243100653421006534210065432100654321006543210061543200562431005642310056432100654320106543201065243100654231006543210065432100564320106532410065423100654321006543210065243100653421006534210065432100654321006543210061543200562431005642310056432100654321006543210065243100654231006543210065432100654321006532410065423100654321006543210065243100653421006534210065432100654321006543210061543200651342006531420065431200654321006543210065134200653142006543120065213400654321006532410065423100645312006543210065243100643512006534210065432100654321006543210061325400651342006531420056432100654321006543210064125300642153006543210065214300654321006532410064315200654321006543210064135200653421006534210065432100654321006543210042106530651342006531420056432100654321006543210064125300642153006543210065214300654321006532410064315200654321006543210064135200653421006534210065432100654321006543210043651020562431005642310056432100654320106543201064352100645321006453210065432100564320106543210064532100645312006543210065342100653421006543210065432100654321006543210043651020562431005642310064530210654320106453102064352100645321006453120065431200564320106543210064532100645312006543210065342100643512006543210065432100654321006543210043651020562431005642310046532010654320106543201064352100645321006453210065432100564320106542310054623010645312006543210065342100653421006543210065432100654321006543210043651020562431005642310045631020654320106453102064352100645321006453210065432100564320106542310054623010645312006543210065342100653421006543210065432100654321006543210043651020562431005642310056432100654320106543201065243100645321006453210065432100564320106532410064523100645312006543210065243100653421006543210065432100654321006543210043651020562431005642310065431200654320106543201065243100645321006453120065431200564320106532410064523100645312006543210065243100643512006543210065432100654321006543210043651020651342005642310056432100654320106543201064125300645321006453210065432100564320106532410064523100645312006543210064135200653421006543210065432100654321006543210043651020651342006531420056432100654320106543201064125300642153006453210065214300564320106532410064523100645312006543210064135200653421006543210065432100654321006543210043651020463520104653201034651020654320106354102064352100645321006354210065432100564320106543210054632010645312006534210054362010643512006543210065432100654321006543210043651020463520104653201043650120436510206354102064352100645321006354120065431200564320106543210054632010536402106534210054362010534602106543210065432100654321006543210043651020463520104653201034651020654320106354102064352100645321006354210065432100564320106543210054632010645312006534210054362010643512006543210065432100654321006543210042651030463520104653201034651020436510206043215064352100645321006354210065432100564320106543210054632010536402106534210054362010534602106543210065432100654321006543210043651020562431005642310034651020654320106354102064352100645321006354210065432100564320106532410064523100645312006534210064253100643512006543210065432100654321006543210043651020562431005642310043650120654320106354102064352100645321006354120065431200564320106532410064523100645312006534210064253100643512006543210065432100654321006543210043651020562431005642310034651020654320106354102064352100645321006354210065432100564320106532410054623010645312006534210054263010643512006543210065432100654321006543210042651030562431005642310034651020654320106043215064352100645321006354210065432100564320106532410054623010645312006534210054263010643512006543210065432100654321006543210052641300562431004653210064531200654321006543210064352100645312006453120065431200654321006543210064532100654321006453120065342100635412006543210065432100654321006453120052641300562431005642310064531200654321006543210064352100645312006453120065431200654321006542310064523100654321006453120065342100635412006543210065432100654321006543210052641300562431006541320064531200654321006543210064352100645213006453120065421300654321006542310064523100654321006453120065342100635412006543210065432100645312006543210052641300562431006541320064531200654321006543210064352100645213006453120065421300654321006542310064523100654321006453120065342100635412006543210065432100654321006453120061532400651342006541320064531200654321006543210064125300645213006453120065312400654321006532410063514200654321006453120064135200635412006543210065432100654321006543210060423510640253106541320064531200654321006543210063215400635214006453120065312400654321006532410063514200654321006453120064135200614325006543210065432100645312006543210043650210463520104653210064531200654321006543210064352100645312006354120065431200654321006543210064532100653421006453120064352100634512006543210065432100654321006453120043650210562431004653210064531200653420106534201064352100645312006354120065431200563420106543210064532100653421006453120064352100634512006543210065432100654321006543210052641300562431004653210063540210653420106435102064352100645312006354120065431200563420106543210064532100653421005364021064352100634512006543210065432100645312006543210052641300562431006541320064531200654321006543210064352100645213006354120065421300654321006542310064523100653421006453120064352100634512006543210065432100654321006453120052641300562431006541320064531200654321006543210064352100645213006354120065421300654321006532410063514200653421006453120064253100634512006543210065432100654321006543210061532400651342006541320064531200654321006543210063215400635214006354120065312400654321006532410063514200653421006453120064253100624513006543210065432100645312006543210052643100562431004652310046532100654321006543210064352100645231006453210065432100654321006542310065432100645321006453210065432100654321006543210065423100654231006543210052643100562431004652310046532100654321006543210064352100645231006453210065432100654321006542310065432100645321006453210065432100654321006543210065423100654231006543210052643100562431004652310046532100654320106543201064352100645231006354210065432100564320106542310065342100645321005463201064352100643512006543210065423100654321006543210052643100562431004652310046532100654320106543201064352100645231006354210065432100564320106542310065342100645321005463201064352100643512006543210065423100654321006543210052643100562431003652401036542010654320106543201064352100635241006354210065432100564320106532410065342100645321005463201043265010643512006542310064315200654321006543210052643100562431003652401036542010654320106543201064352100635241006354210065432100564320106532410065342100645321005463201043265010643512006542310064315200654321006543210043652100463521004652310046532100654321006543210064351200645231006354210065432100654321006542310065342100645321006453210064352100654321006435120065432100654321006543210043652100463521004652310064351200654321006543210064351200645231006345120065341200654321006542310064351200635412006453210064352100654321006435120065432100654321006543210052643100562431004652310046532100654321006543210064351200635241006354210065432100654321006532410065342100645321006453210063254100654231006435120064315200654321006543210052643100562431004652310046532100654321006543210064351200635241006354210065432100654321006532410065342100645321006453210063254100654231006435120064315200654321006543210052643100562431004652310046532100654321006543210064351200635241006354210065432100654321006532410065342100645321006453210063254100654231006435120065432100643152006543210061543200651432006431520064351200654321006543210063251400634152006345120065132400654321006431520064351200615324006453210063254100654231006435120065432100643152006543210032654100362541003652410036542100654321006543210063254100635241006354210065432100654321006532410065342100645321006453210065432100643521006435210064325100643251006543210032654100362541003652410036542100654321006543210063254100635241006354210065432100654321006532410065342100645321006453210065432100643521006435210064325100643251006543210061543200562430105642301056432010564320106543201065243100654231006543210056432100654321006543210065423100654321005643201065243100653421005634201065324100563240106543210061543200561430205641302056431020564320106532104065143200654132006543120056321400654321006543210065423100654321005643201065243100653421005634201065324100563240106543210061532400562430105642301056432010564320106543201065243100654132006543120056421300654321006543210065423100654321006543210065243100654321006543210065423100654231006543210061532400562430105641302056431020564320106542103065143200654132006543120056321400654321006543210065423100654321006543210065243100654321006543210065423100654231006543210061532400561430205642301056341020563420106524103065243100654132006543120056421300654321006543210065423100563420105643201056243010653421006543210065423100562430106543210061532400561430205641302056341020563420106523104065143200654132006543120056321400654321006543210065423100563420105643201056243010653421006543210065423100562430106543210061432500562430105642301056432010564320106543201065143200654132006543120056321400654321006543210065423100653421006543210065243100654321006534210065432100654321006543210060432510562430105642301056431020564320106543102065143200654132006543120056321400654321006543210065423100653421006543210065243100654321006534210065432100654321006543210061432500561340205631402056432010563240106521403065143200654132006543120056321400654321006543210065423100652431006543210065243100654231006534210065324100654321006543210060432510561340205631402056431020563240106521304065143200654132006543120056321400654321006543210065423100652431006543210065243100654231006534210065324100654321006543210061432500562430105642301056432010564320106543201061243500614235006143250056321400654321006543210065423100652431006543210065243100654231006534210065432100653241006543210050432610562430105642301056432010564320106543201061243500614235006143250046321500614325006543210065423100652431006543210065243100654231006534210065432100653241006543210053610420562430105641302056431020564320106542103065243100654132006543120056421300654321006543210065423100564320106543210065243100654321005643201065423100564230106543210032610540562430104651203046521030564320106542103065243100645123006452130056421300654321005463021054603210564320106543210065243100654321005643201065423100564230106543210061432500562430105641302056431020564320106542103065143200645123006543120056321400654321006354120065423100653421006543210065243100654321006543210065432100654321006543210041520630562430104651203056431020564320106542103062341500645123006452130046320510654321005364021064513200653421006543210065243100654321006543210065432100654321006543210061432500561340205641302046521030564230106531204065143200645123006543120056321400654321006354120036514020564230106543210065243100564230105643201065423100654321006543210032610540561340204651203046521030564230106430215065143200645123006452130046320510654321005364021035604120564230106543210065243100564230105643201065423100654321006543210061432500562430105641302056431020564320106542103061243500614235006143250056321400654321006354120063514200652431006543210065243100654231006543210065432100654231006543210050432610562430105641302056431020564320106542103061243500614235006143250046321500614325006354120063514200652431006543210065243100654231006543210065432100654231006543210061432500461520304651203056431020564320106532104064152300645123006543120056321400654321004365021065423100563420106534210065243100564320106543210065432100564320106543210021430650362510403652104056431020564320106432015063251400635214006543120046320510654321004365021065423100563420106534210065243100564320106543210065432100564320106543210061432500461520304651203056431020564320106532104061243500614235006143250056321400654321004365021063514200652431006534210063154200654231006543210065432100654321006543210050432610461520304651203056431020564320106432015061243500614235006143250046321500614325004365021063514200652431006534210063154200654231006543210065432100654321006543210061432500162430501642305016432050564320106532104061243500614235006143250056321400654321004365021043605210562430106524310043065210564230106542310056432010654321006543210010432650052431600542316005432160164320506432105050243610504236105043261046321500614325004365021043605210562430106524310043065210564230106542310056432010654321006543210061543200562430105642301056432010564320106543201065243100654231006543210056432100654321006543210065432100654321005643201065342100653421005634201065432100564320106543210061543200562430105642301056431020564320106543102065243100654231006543120056431200654321006543210065432100654321005643201065342100653421005634201065432100564320106543210061543200562430105642301056432010564320106543201065243100654231006543210056432100654321006532410065423100654321005643201065243100653421005634201065432100654321006543210061543200562430105642301056432010564320106543201065134200653142006543120056213400654321006532410065423100654321005643201065243100653421005634201065432100654321006543210053106420561340205631402056432010564320106521403065134200653142006543210056214300654321006532410065423100654321005643201065243100653421005634201056432010654321006543210032106540561340205631402056432010564320106521403065134200653142006543210056214300654321006532410065423100654321005643201065243100653421005634201056432010654321006543210052641300562430104653201056432010564320106543201065243100645312006453120056431200654321006543210064532100654321006543210065342100654321006543210065432100654321006543210052641300562430104653201056431020564320106543102065243100645213006453120056421300645312006543210064532100654321005463021065342100654321006543210065432100654321006543210052641300562430105642301056432010564320106543201065243100645312006453120056431200654321006542310064523100564320105643201065342100654321005634201065432100654321006543210052641300562430105642301056431020564320106543102065243100645213006453120056421300654321006542310064523100564320104653102065342100654321005634201065432100654321006543210052641300562430105642301056432010564320106543201065243100645213006453120056421300654321006542310064523100654321006543210065342100654321006543210065432100654321006543210061532400562430105642301056432010564320106543201065134200645213006453120056312400645312006542310064523100654321006453120065342100654321006543210065432100654321006543210052641300561340205642301056432010564320106543201065134200645213006453120056312400654321006532410064523100654321006543210065243100654321006543210065432100654321006543210060423510561340205631402056432010564320106521403064125300645213006453120056312400654321006532410063514200654321006543210065243100654321006543210065432100654321006543210043650210463510204653201046351020563420106534102064352100645312006453120056431200654321006543210064532100563420103654102046352010634512006543210065432100563420106543210043650210463510204653201046351020463510206534102064352100645312006453120056431200645312006543210064532100563420103564012046352010534602106543210065432100563420106543210043650210463510204653201046351020563420106534102064352100645213006453120056421300654321006542310064523100563420103654102046352010634512006543210065432100654321006543210052641300463510204653201046351020563420106534102064352100645213006453120056312400645312006542310064523100563420103564012046352010634512006543210065432100654321006543210043650210462510305642301046351020563420106524103065243100645213006453120056421300654321006532410064523100563420103654102046253010634512006543210056342010654321006543210052641300462510305631402046351020563420106513204065134200645213006453120056312400654321006532410064523100563420103654102046253010634512006543210056342010654321006543210042651300463520104653201056432010564320106543201062451300625413006354120056431200635412006543210064532100653421006354120064352100654321006345120065432100654321006543210042651300463520104653201056431020564320106543102062351400625314006354120056321400635412006543210064532100653421005364021064352100654321005346021065432100654321006543210042651300562430105642301056432010564320106543201062451300625413006354120056431200635412006543210064532100653421006354120064352100654321006345120065432100654321006543210042651300562430105642301056431020564320106543102062351400625314006354120056321400635412006543210064532100653421005364021064352100654321005346021065432100654321006543210042651300463520104653201056432010564320106543201062351400625314006254130056321400635412006543210064532100653421006354120064352100654321006345120065432100654321006543210050432610463520104653201056432010564320106543201061342500614325006143250046321500614325006543210064532100653421006354120064352100654321006345120065432100654321006543210042651300562430105642301056432010564320106543201062351400625314006254130056321400635412006532410064523100653421006354120064253100654321006345120065432100654321006543210050432610562430105642301056432010564320106543201061342500614325006143250046321500614325006532410063514200653421006354120063154200654321006345120065432100654321006543210052640310562430104653102045630120465310206543102065243100645312005463021056431200645312006543210054632100564320106543210065342100635412003654102065432100564320105463021052640310562430104653102045630120465310206543102065243100645213005463021056421300645312006542310054623100564320106543210065342100635412003654102065432100654321006453120052640310561340204652103045630120465310206542103065134200645213005463021056421300645312006542310054623100564320106543210065342100635412003654102056432010654321006543210032610540362150404652103045630120465310206430215063215400645213005463021046302510645312006542310043605210564320106543210065342100635412003654102046531020645312006543210052643100562430104652301046532010564320106543201065243100645231006453210056432100654321006542310065432100645321004653201065432100654321005643201065423100564230106543210052643100562430104652301046532010564320106543201065243100645231006453210056432100654321006542310065432100645321004653201065432100654321005643201065423100564230106543210043652100463520104652301046532010564320106543201064351200645231006354210056432100654321006542310065342100645321004653201064352100654321006543210065432100654321006543210043652100463520104652301046532010564320106543201064351200645231006345120056341200654321006542310065342100645321004653201064352100654321006543210065432100654321006543210043652100463150203652401046532010564230106542301064351200645231006354210056432100654321005632401065342100645321004652301064253100564230105643201065423100654321006543210043652100463150203652401046532010564230106542301064351200645231006354210056432100654321005632401065342100645321004652301064253100564230105643201065423100654321006543210052643100562430104652301046532010564320106543201064351200635241006354210056432100654321006532410065342100645321004653201063254100654231006543210065432100654231006543210052643100562430104652301046532010564320106543201064251300634152006345120056132400654321006532410065342100645321004653201063254100654231006543210065432100654231006543210043560210463510204652301036451020463510206534102064351200645231006345120056341200643512006542310065342100645321004653201054362100564320106543210065432100564320106543210043560210463510204652301045360120463510206534102064351200645231005436021056341200643512006542310054360210635412003654102054362100564320106543210065432100564320106543210043560210463510204652301036451020463510206534102064351200635241006345120056341200643512006532410065342100645321004653201053264100654231006543210065432100654321006543210043560210463510204652301045360120463510206534102064251300635241006345120056241300643512006532410064351200635412004653201053264100654231006543210065432100654321006543210043560210463510203641502036451020463510206534102064351200634152006345120056341200643512006532410065342100645321004653201043265100564230106542310056432010654321006543210043560210462510303641502036451020463510206513204064251300634152006345120056132400643512006532410065342100645321004653201043265100564230106542310056432010654321006543210032654100362540103652401036542010564320106543201063254100635241006354210056432100654321006532410065342100645321004653201065432100643521004635201064325100463250106543210032654100362540103652401036542010564320106543201063254100635241006354210056432100654321006532410065342100645321004653201065432100643521004635201064325100463250106543210061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065423100654213006543210065243100652413006534210065214300653241006532140061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065423100654213006543210065243100652413006543210065214300654231006542130061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065423100654213006534210065243100652413006543210065214300654321006543120061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065423100654213006524310065243100652413006542310065214300654321006543210061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065423100654213006514320065243100652413006541320065214300654312006543210061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065432100654312006543210065342100653412006534210065432100654321006543120061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006532410065423100654312006543210065243100653412006534210065214300654321006543210061543200561432005641320056431200564321006543210065143200654132006543120065432100564321006521430065423100654213006543210065243100652413006534210065214300654312006543210061543200561243005621430056431200564321006543210065124300652143006543120065432100564321006521430065423100654213006543210065243100652413006534210065432100652143006521340043651020561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065432100654312006543210065342100653412006543210065432100654321006543120043651020561432005641320056431200564321006543210065143200654132006543120065432100564321006542310065423100654312006543210065342100653412006543210065432100654321006543210043651020561432005641320056431200564321006543210065143200654132006543120065432100564321006541320065423100654213006543210065342100653412006543210065214300654312006543210043651020561243005621430056431200564321006543210065124300652143006543120065432100564321006521430065423100654213006543210065243100652413006543210065432100654321006543120043651020561243005621430056431200564321006543210065124300652143006543120065432100564321006521430065423100654213006521430065134200652413006543210065432100654321006521430043651020561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065432100654312006534210065342100653412006543210065432100654321006543120043651020561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065432100654312006534210065342100653412006543210065432100654321006543210043651020561432005641320056431200564321006543210065143200654132006543120065432100564321006543210065432100654312006534210065342100653412006543210065432100654312006543210043651020561243005621430056431200564321006543210065124300652143006543120065432100564321006521430065423100654213006534210065243100652413006543210065432100654321006543120043651020561243005621430056431200564321006543210065124300652143006543120065432100564321006521430065423100654213006534210065243100652413006543210065432100654321006543210043651020561243005621430056431200564321006543210065124300652143006543120065432100564321006521430065423100654213006512430065243100652413006521430065432100654312006543210052643100561432004652310046532100564321006543210065143200645231006453210065432100564321006542310065432100654321006543210065432100654321006543210065423100654231006543210052643100561432005641320056431200564321006543210065143200654132006543120065432100564321006541320065431200654213006543210065432100653412006543210065314200654231006543210043652010561432004652310046532100564321006543210065143200645231006453210065432100564321006542310065342100654321006543210065342100653412006543210065423100654321006543210043652010561432004652310056431200564321006543210065143200645231006543120065432100564321006542310065341200654312006543210065342100653412006543210065423100654321006543210052643100561432004652310046532100564321006543210065143200645231006453210065432100564321006532410065342100654321006543210065243100653412006542310065314200654321006543210052643100561432004652310046532100564321006543210065143200645231006453210065432100564321006532410065342100654321006543210065243100653412006542310065314200654321006543210043652100462513004652310056341200564321006543210064251300645231006534120065432100564321006542310065341200654312006543210065342100654321006534120065432100654321006534120043652100561423004652310056341200564321006543210065142300645231006534120065432100564321006532410065341200654312006543210065243100654231006534120065314200654321006543210043652100561423005641320056341200564321006543210065142300654132006534120065432100564321006531420065241300654213006543210065243100654231006534120065214300653412006543210043652100561324005631420056341200564321006543210065132400653142006534120065432100564321006521430065241300654213006543210065243100654231006534120065432100653142006513240032654100362541003652410036542100564321006543210063254100635241006354210065432100564321006532410065342100654321006543210065432100653421006534210065324100653241006543210032654100362541003652410036542100564321006543210063254100635241006354210065432100564321006532410065342100654321006543210065432100653421006534210065324100653241006543210052643010561432004652310046532100465321006543210065143200645231006453210064532100564321006542310065432100546321006543210065432100654321006543210065423100654231006543210052643010561432004652310046532100465321006543210065143200645231006453210064532100564321006541320065431200546213006543210065432100654321006543210065423100654231006543210043651020561432004652310046532100456320106453201065143200645231006453210054632010465320106542310065432100546321006543210065432100654321006543210065423100654321006543210043651020561432004652310046532100456320106453201065143200645231006453210054632010465320106542310065431200546312006543210065432100653412006543210065423100654321006543210043651020561432003562401035642010456320106453201065143200536240105364201054632010465320106542310065432100546321006543210032654010654321006542310065423100654321006543210043651020561432003562401035642010456320106453201065143200536240105364201054632010465320106542310065432100546321006543210032654010654321006542310065423100654321006543210043652010462513004652310046532100465321006543210064251300645231006453210064532100564321006542310065341200546312006543210065342100654321006543210065432100654321006543210043652010462513004652310046532100465321006543210064251300645231006453210064532100564321006541320065341200546213006534120065342100654321006534120065432100654321006543210043615020462513004652310046532100465321006543210064251300645231006453210064532100564321006542310065341200546312006543210065342100654231006543210065423100654321006543210043615020462513004652310046532100465321006543210064251300645231006453210064532100564321006541320065341200546213006543210065342100654231006543210065314200654321006543210043652010561324004652310046532100465321006543210065132400645231006453210064532100564321006521430065241300546213006543210065243100654231006543210065432100654231006543210043652010461325004652310046532100465321006543210064132500645231006453210064532100564321006512340065132400436215006513240065243100654231006534120065432100653142006543210043651020462513004652310046351200465321006543210064251300645231006435120064532100564321006542310065341200546312006534120054362100654321006543210065432100654321006534120043651020462513004652310046351200456320106453201064251300645231006435120054632010465320106542310065341200546312006534120054362100654321006543210065432100654321006543210043651020462513004652310045360210456320106354102064251300645231005436021054632010365410206542310065341200546312006534120054362100654321006543210065432100653412006543210043651020462513004652310046351200465321006543210064251300645231006435120064532100564321006521430065241300546213006534120054263100654231006543210065432100654321006534120043651020462513004631520046351200465321006543210064251300643152006435120064532100564321006521430065241300546213006534120043265100654231006542310065432100654321006543210043651020461325004631520046351200465321006543210064132500643152006435120064532100564321006521430065241300436215006513240043265100654231006531420065432100653412006543210032654010362541003652410036542100465321006543210063254100635241006354210064532100564321006532410065342100546321006543210065432100653421006543210065324100654231006543210032654010362541003652410036542100465321006543210063254100635241006354210064532100564321006532410065342100546321006543210065432100653421006543210065324100654231006543210032654010362541003652410034652010346520106354201063254100635241004365201043652010365420106532410065342100546321006534210065432100543621006543210065324100326540106543210032654010362541003652410034652010346520106354201063254100635241004365201043652010365420106532410065342100546321006534210065432100543621006543210065324100326540106543210051643200561432004651320046531200465321006543210065143200645132006453120064532100564321006541320065431200654321005463210065432100654312006543210065413200654231006542130051643200561432004651320046531200465321006543210065143200645132006453120064532100564321006541320065431200654321005463210065432100654312006543210065413200654321006543120051643200561432004651320046531200465321006543210065143200645132006453120064532100564321006541320065431200654321005463210065432100654312006542310065413200654321006543210051643200561432004651320046531200465321006543210065143200645132006453120064532100564321006541320065431200654321005463210065432100654312006541320065413200654312006543210032654100362541003652410036542100465321006543210063254100635241006354210064532100564321006532410065342100654321005463210065432100654321006543210065423100654231006543210032654100362541004651320046531200465321006543210063254100645132006453120064532100564321006541320065431200654321005463210065421300654312006543210065413200654231006543210032654100362541003652410036542100365421006543210063254100635241006354210063542100564321006532410065342100653421005463210065432100543621006543210065423100654321006543210032654100362541003652410036542100365421006543210063254100635241006354210063542100564321006532410065342100653421005463210065431200543612006543210065423100654321006543210032465010342650103652410036542100265431006543210043265010635241006354210062543100564321006532410065342100652431005463210065432100543621006542310054326100654321006543210032465010342650103652410036542100265431006543210043265010635241006354210062543100564321006532410065342100652431005463210065432100543621006542310054326100654321006543210032654100362541003652410036541200365421006543210063254100635241006354120063542100564321006532410065341200653421005463210065431200654321005436210065432100654321006543120032654100362541003652410036541200265431006543210063254100635241006354120062543100564321006532410065341200652431005463210065431200654231005436210054326100654321006543210032654100362541003652410026541300265431006543210063254100635241006254130062543100564321006532410065241300652431005463210065421300654231005436210043216500654312006543210021654300261543002651430026541300265431006543210062154300625143006254130062543100564321006521430065241300652431005463210065421300654231005436210065432100543261005432160060543210650432106540321065430210654320106543210065432100653421006532410065321400653210406354210063524100635214006352104063254100632514006325104063215400632150406321054060543210650432106540321065430210654320106543210065432100654321006542310065421300654210306453210064523100645213006452103065432100654312006543102065413200654130206541032060354210630542106540321065430210654320106543210063254100653421006532410065421300654210306354210063524100645213006452103065432100621543006215403062145300621450306543210060154320610543206540132065410320654320106543210061054320653421006532410065310420653102406354210063524100635104206351024065410320610534206105324061035420610352406543210060543210650432106540321065430210654320106543210065342100654321006543210065431200654310206543210065432100654312006543102065342100653412006534102065432100654320106543021060325410650432106540321065430210654320106543210065143200654132006532410065321400654310206543210064523100645213006543102064253100642513006534102065432100654321006543120060215430620154306210543065430210654320106543210062015430621054306532410065321400653210406543210061405320635124006351204061045320631524006315204065432010654321006210543060534210650432106450321065430210654320106543210065342100645231006542310065431200654310206453210065432100645132006451302065432100654321006543201064523100645230106543210060514320650413206450321065430210654320106543210065342100645032106542310065421300654210306453210065430210645123006451203065432100653412006534102063514200635140206543210060534210640523106450321065340210654320106543210064251300645231006542310065241300654310206354210065341200645123006451302064153200654321006415032065432100654321006534120060425130640523106350412065340210645230106543210064152300635140206532401065241300654210306354210065341200645123006251403063154200645230106415023061405320654321006543210060214350620415306240513064250310645230106543210061032540613052406532401065230410653210406354210063150420635124006250314063154200635140206205134060215430653412006543210060325410630524106350421065340210654320106543210062143500624153006532410065231400654310206354210064251300625134006451302062154300645231006415032065432100614053206104352060435210640532106450321065430210654320106543210063254100635241006532410065431200654310206354210065342100645132006451302065432100641532006415302061435200614350206543210060435210640532106450321065430210654320106543210063254100635241006532410065431200654310206354210065342100645132006451302065432100641532006415302061435200614350206543210060543210650432106540321065430210654320106543210064352100645321006543210065431200654310206543210064532100645312006453102064352100643512006435102065432100654320106543021060543210650432106540321065430210654320106543210064352100645321006543210065431200654310206543210064532100645312006453102064352100643512006435102065432100654321006543120060215430620154306210543065430210654320106543210064352100645321006543210065431200654310206543210064532100645312006453102064352100643512006435102065432010654321006543210060215430620154306210543065430210654320106543210061025430612054306543210065431200654310206210543064532100645312006453102064352100643512006435102065431020654312006543210060543210650432106540321065430210654320106543210065243100654231006543210065432100654320106543210065423100654321006543201065243100653421006534201065324100653240106543210060321540650432106540321065430210654320106543210065043210654032106543021065321400653210406543210065423100654321006543201065243100653421006534201065324100653240106543210060532410650432106540321065430210654320106543210065243100654132006543120065421300654320106543210065423100654321006543210065243100654321006543210065423100654231006543210060421530650432106540321065430210654320106543210065143200645023106452031065321400654210306453120064513200654321006251043065243100654321006543210065423100654231006543210060531420650431206540321065430210653420106543210065143020654132006543021065421300652410306543210065423100653420106543201065243010653421006543210065423100652430106543210060321540650431206540321065430210653420106543210063051240635014206543021065321400652310406354021065423100653420106251034065243010621504306543210065423100652430106543210060432510650432106540321065430210654320106543210064152300645123006543120065321400654320106354120065423100653421006543210065243100654321006534210065432100654321006543210060431520650432106540321061430520654320106543210061340520614305206143052065321400654310206354120064513200653421006251043064153200654321006215043060432510654321006543210060432510650432106540321065430210653240106543210064152300645123006543120065321400652140306354120065423100652431006543210065243100654231006534210064105320654321006543210060321540650432106540321061430520653240106543210061240530614205306143052065321400652130406354120064513200652431006251043064153200654231006215043060214530654321006543210060432510650432106540321065430210654320106543210061243500614235006143250065321400654320106354120063514200652431006451032063154200654231006415032065432100641053206043251060521430650432106450132064510320654320106543210065243100645013206451032065421300654210306453021064503210654320106543210065243100654321006543201065423100654230106251043060521430650432106450132064510320654320106543210063251400645013206451032065321400654210306354021064503210653421006543210065243100654321006543210064510320654321006251043060521430650432106450123064510320654230106543210064152300645012306451032065321400653120406354021063504120654230106543210065243100654230106543201065423100654321006251043060521430640513206450132064510320654320106543210062150430625104306451032065321400653210406354021064503210653420106534210064053210654320106543210065432100654320106132054060432510640513206450132064510320654320106543210061243500614235006143250065321400653210406354021063504210652431006415032063054210654231006451032065432100654321006032154060432510640513206450132064510320654320106543210060243510604235106043251065321400653210406354021063504210652430106524310063054210654230106542310065432010654321006032154060543210650432106540321065430210654320106543210064352100645321006543210065432100654320106543210065432100654321006543201065342100653421006534201065432100654320106543210060541320650432106540321065430210654320106543210064352100645321006543021065431200654310206543210065432100645312006453102065342100643512006435102065432100654320106543210060543210650342106530421065430210654320106543210065243100654231006543210065432100654320106532410065423100654321006543201065243100653421006534201065432100654321006543210060214530650342106530421065430210654320106543210065134200653142006543120065213400654320106532410065423100645312006543201065243100643512006534201065432100654321006543210060215430640153206410532065430210654320106543210064015320641053206543210065214300652140306532410064305210654321006543201064035210653421006534201065432010654321006543210060215430620154306210543065430210654320106543210062015430621054306543210065214300652140306210543064305210654321006543201064035210653421006534201065432010654321006543210060542310650432106540321064530210654320106543210064352100645312006453120065431200654320106543210064532100654321006453021065342100635412006543210065432100654321006453120060542310650341206540321064530210654320106543210064352100645312006453120065431200654320106542310064523100654320106453012065342100635412006534201065432100654321006543210060531420650341206540321064530210654320106543210064352100645213006453021065421300654310206542310064523100654320106453012065342100635412006435102065432100645312006543210060532410650342106540321064530210654320106543210064352100645213006453120065421300654320106542310064523100654321006453021065342100635412006543210065432100654321006453120060532410640153206410532064530210654320106543210064015320645213006453120065312400654320106532410063514200654321006453021064035210635412006543210065432100654321006543210060214530620154306210543064530210654320106543210062105430612045306453120065312400652140306210543063514200654321006251043064035210604325106543210065432100645312006543210060541320650431206540321063540210653420106543210064351020645312006354021065431200653410206543210064532100653420106354012064352010634502106543210065432100653420106354021060541320650431206540321063540210653420106543210064351020645213006354021065421300653410206542310064523100653420106354012064352010634502106543210065432100654321006453120060541320640152306410532063540210653420106543210064251030645213006354021065421300652410306532410063514200653420106354012063154020634502106543210065342010654321006543210060213540620153406210543063540210653420106543210061024350612045306354021065312400651320406210543063514200653420106153024063154020613504206543210064351020645312006543210060543210650432106540321065430210654320106543210064352100645231006453210065432100654320106542310065432100645321006453201065432100654321006543201065423100654230106543210060543210650432106540321065430210654320106543210064352100645231006453210065432100654320106542310065432100645321006453201065432100654321006543201065423100654230106543210060543210650432106540321064350210654320106543210064351200645231006354210065432100654320106542310065342100645321006453201064352100654321006435021065432100654321006543210060452310640523106540321064350210654320106543210064351200645231006345120065341200654320106542310064351200635412006453201064352100654321006435021065432100654321006543210060543210650432106430512064350210654230106543210064351200635240106354210065432100654230106532401065342100645321006452301063254100654230106435012064305210654321006543210060543210650432106430512064350210654230106543210064351200635240106354210065432100654230106532401065342100645321006452301063254100654230106435012064305210654321006543210060543210650432106430521064350210654320106543210064351200635241006354210065432100654320106532410065342100645321006453201063254100654231006435021065432100643052106543210060143520610435206430521064350210654320106543210061043520634152006345120065132400654320106431520064351200615324006453201063254100654231006435021065432100643052106543210060543210650432106540321065430210654320106543210063254100635241006354210065432100654320106532410065342100645321006453201065432100643521006435201064325100643250106543210060543210650432106540321065430210654320106543210063254100635241006354210065432100654320106532410065342100645321006453201065432100643521006435201064325100643250106543210060543210561432005641320056431200564321006543210065143200654132006543120065432100654321006543210065423100654213006543210065243100652413006534210065214300653241006532140060532140561432006540321065430210654320106543210065143200654032106543021065432010654210306543210065423100654213006543210065243100652413006543210065214300654231006542130060432150650432106540321065430210654320106543210065043210654032106543021065432010653210406543210065423100654213006534210065243100652413006543210065214300654321006543120060432150650432106540321065430210654320106543210065043210654032106543021065432010653210406543210065423100654213006524310065243100652413006542310065214300654321006543210060432150650432106540321065430210654320106543210060143250604132506043125060432150653210406543210065423100654213006514320065243100652413006541320065214300654312006543210060543210561432005641320056431200564321006543210065143200654132006543120065432100654321006543210065432100654312006543210065342100653412006534210065432100654321006543120060543120561432005641320056431200654320106543210065143200654132006543120065432010654320106532410065423100654312006543210065243100653412006534210065214300654321006543210060214350650243106520431065430210654320106543210065024310652043106543021065432010651032406521430065423100654213006543210065243100652413006534210065214300654312006543210060543210561243005621430056431200564321006543210065124300652143006543120065432100654321006521430065423100654213006543210065243100652413006534210065432100652143006521340060542130561432005641320065430210654320106543210065143200654132006543021065432010654310206543210065432100654312006543210065342100653412006543210065432100654321006543120060532140561432006540321065430210654320106543210065143200654032106453012065432010654210306542310064523010654312006543210065342100653412006543210065432100654321006543210060413250650243106540321065430210654320106543210065024310645210306453012064531020653021406541320064523010645203106543210065342100653412006543210065214300654312006543210060542130561243005621430065430210654320106543210065124300652143006543021065432010654310206521430065423100654213006543210065243100652413006543210065432100654321006543120060532140650243106520431065430210654320106543210065024310652043106543021065432010653120406521430065423100654213006521430065134200652413006543210065432100654321006521430060542130561432005641320065430210654320106543210062451030625410306354012063541020654310206543210064532010645302106534210064352010643502106543210065432100654321006543120060432150650432106540321065430210654320106543210062351040625310406354012063541020653210406543210064532010645302106534210064352010643502106543210065432100654321006543210060432150650432106540321065430210654320106543210060342150604321506043125060432150653210406543210064532010645302106534210064352010643502106543210065432100654312006543210060542130561243005621430065430210654320106543210065124300652143006354012063541020654310206521430065423100654213006534210065243100652413006543210065432100654321006543120060432150650243106520431065430210654320106543210065024310652043106354012063541020653210406521430064523010654213006534210064253010652413006543210065432100654321006543210060432150650243106520431065430210654320106543210060124350602143506043125060432150653210406521430063514020635104206512430063154020631504206521430065432100654312006543210060543210561432005641320056431200564321006543210065143200645231006453210065432100654321006542310065432100654321006543210065432100654321006543210065423100654231006543210060543210561432005641320056431200564321006543210065143200654132006543120065432100654321006541320065431200654213006543210065432100653412006543210065314200654231006543210060543120561432005641320056431200654320106543210065143200645231006453210065432010654320106542310065342100654321006453201065342100653412006543210065423100654321006543210060452130561432005641320065340210654320106543210065143200645231006534021065432010653410206542310065341200654312006453201065342100653412006543210065423100654321006543210060543120561432005641320056431200654320106543210065143200635240106354201065432010654320106532410065342100654321006453201063254010653412006542310065314200654321006543210060143250650432106530421065340210654320106543210065043210634150206345102065432010650321406532410065342100654321006453201063254010653412006542310065314200654321006543210060543210561423005641320056341200564321006543210064251300645231006534120065432100654321006542310065341200654312006543210065342100654321006534120065432100654321006534120060543210561423005641320056341200564321006543210065142300645231006534120065432100654321006532410065341200654312006543210065243100654231006534120065314200654321006543210060543210561423005641320056341200564321006543210065142300654132006534120065432100654321006531420065241300654213006543210065243100654231006534120065214300653412006543210060543210561324005631420056341200564321006543210065132400653142006534120065432100654321006521430065241300654213006543210065243100654231006534120065432100653142006513240060543210561432005641320056431200564321006543210063254100635241006354210065432100654321006532410065342100654321006543210065432100653421006534210065324100653241006543210060543210561432005641320056431200564321006543210063254100635241006354210065432100654321006532410065342100654321006543210065432100653421006534210065324100653241006543210051643020561432004652310046532100645320106543210065143200645230106453201064532010654320106542310065432100645321006543210065432100654321006453201065423100645230106543210051643020561432006540321065430210645320106543210065143200645130206453102064532010654210306541320065431200645213006543210065432100654321006453201065423100645230106543210051643020561423004652310056341200645320106543210064251300645230106453201064532010654320106542310065341200645312006543210065342100654321006543210065432100654321006543210051643020561423005641320065340210645320106543210064251300645230106453102064532010654310206541320065341200645213006534120065342100654321006435021065432100654321006543210051624030561423005361402056341200645230106543210064251300635140206453201064523010654130206542310065341200645312006543210065342100645230106453201065423100654321006543210051624030561423006350412065340210645230106543210064251300635140206453102064523010654120306541320065341200645213006543210065342100645230106354102065314200654321006543210051643020561324005631420056341200645320106543210065132400645230106453201064532010654320106521430065241300645213006543210065243100654231006543210065432100654231006543210060543120640325105631420056341200645320106543210064032510645230106453201064532010654320106512340065132400635214006513240065243100654231006534120065432100653142006543210042651030462513004652310064350210645320106543210064250310645230106345012063541020654310206542310064350210645312006534120064352100645320106543210065432100645320106435021042651030561324005631420064350210645320106543210064250310645230106345012063541020654310206521430065241300645213006534120064253100654231006543210065432100654321006534120051632040561324006430521064350210645320106543210064250310634051206345012063541020654210306521430065241300645213006534120063254100645230106542310064532010654321006543210060432150640325106430521064350210645320106543210061032540613052406135024061532040653210406310542063150420635214006513240063254100635140206531420063541020653412006543210051643020561432003652410036542100645320106543210063254100635240106354201064532010654320106532410065342100645321006543210065432100653421006354201065324100635240106543210051643020561432003652410036542100645320106543210063254100635240106354201064532010654320106532410065342100645321006543210065432100653421006354201065324100635240106543210051643200561432004651320046531200465321006543210065143200645132006453120064532100654321006541320065431200654321006453210065432100654312006543210065413200654231006542130051643200561432004651320046531200465321006543210064351020645132006453120064532100654321006541320065431200654321006453210065432100654312006543210065413200654321006543120051643200561432004651320046531200465321006543210065143200645132006453120064532100654321006541320065431200654321006453210065432100654312006542310065413200654321006543210051643200561432004651320046531200465321006543210065143200645132006453120064532100654321006541320065431200654321006453210065432100654312006541320065413200654312006543210051643200561432004651320046531200465321006543210063254100635241006354210064532100654321006532410065342100654321006453210065432100654321006543210065423100654231006543210051643200561432004651320046531200465321006543210063254100645132006453120064532100654321006541320065431200654321006453210065421300654312006543210065413200654231006543210032654100362541004651320036542100465321006543210063254010635241006354210063542100654321006532410065342100653421006453210065432100643521006543210065423100654321006543210032654100362541004651320046531200465321006543210063254010635241006354210063542100654321006532410065342100653421006453210065431200643512006543210065423100654321006543210032465010342650103652410036542100632540106543210063254010635241006354210062354010652430106532410065342100632540106254301065432100643521006542310064325100654321006543210032465010342650103652410036542100632540106543210063254010635241006354210062354010652430106532410065342100632540106254301065432100643521006542310064325100654321006543210041653200461532004651320036541200365421006543210063254100635241006354120063542100654321006532410065341200653421006453210065431200654321006435210065432100654321006543120032654100362541003652410036541200365421006543210063254100635241006354120062543100654321006532410065341200652431006453210065431200654231006435210064325100654321006543210041653200461532004651320036541200365421006543210063254100635241006254130062543100654321006532410065241300652431006453210065421300654231006435210063215400654312006543210021654300261543002651430026541300265431006543210062154300625143006254130062543100654321006521430065241300652431006453210065421300654231006435210065432100643251006432150060543210560432105640321056430210564320105643210065043210654032106543021065432010654321006543210065423100654213006542103065243100652413006524103065214300652140306521043060543210560432105640321056430210564320105643210065043210654032106543021065432010654321006543210065432100654312006543102065342100653412006534102065432100654320106543021060543210560243105620431056430210564320105643210065024310652043106543021065432010654321006521430065423100654213006543102065243100652413006534102065432100651043206510342060543210560432105640321056430210564320105643210065043210654032106543021065432010654321006542310065432100654321006543201065432100654321006543201065423100654230106543210060543210560214305640321056430210564320105643210065021430654032106543021065432010654321006540321065430210654213006542103065432100653412006534102065314200653140206543210060543210560423105640321056340210564320105643210065042310654032106534021065432010654321006542310065341200654312006543201065342100654321006534021065432100654321006534120060543210560423105630412056340210564230105643210065042310653041206534021065423010654321006531402065341200654312006541302065243100654230106534012065304210654321006543210060543210560214305620413056240310564230105643210065021430652041306524031065423010654321006510324065130420654213006541203065243100653140206514023065104320653412006543210060543210560324105630421056340210564320105643210065032410653042106534021065432010654321006521430065241300654213006543201065243100654231006534021065432100653042106503241060543210560432105640321056430210564320105643210065043210654032106543021065432010654321006532410065342100654321006543201065432100653421006534201065324100653240106543210060543210560432105640321056430210564320105643210065043210654032106543021065432010654321006532410065342100654321006543201065432100653421006534201065324100653240106543210051643200560432104651320046531200465321005643210065043210645132006453120064532100654321006541320065431200654321006543210065432100654312006543210065413200654231006542130051643200560421304651320056430210564320105643210065042130645132006543021065432010654321006541320065430210654320106543102065432100654312006543210065413200654321006543120051643200560321405640321056430210564320105643210065032140654032106543021065432010654321006530412065340120654320106542103065243010654312006542310065413200654321006543210051643200560321405640321056430210564320105643210065032140654032106543021065432010654321006501324065031240650321406542103065243010652403106541320065204310654312006543210051643200560432104651320046531200465321005643210065043210645132006453120064532100654321006532410065342100654321006543210065432100654321006543210065423100654231006543210051643200560432104651320046531200465321005643210065043210645132006453120064532100654321006541320065431200654321006543210065421300654312006543210065413200654231006543210032654100461530204651320036542100563420105643210064153020645132006354210065342010654321006532410065342010653420106543201065432100653421006543210065423100652430106543210032654100461530204651320056430210563420105643210064153020645132006543021065342010654321006532410065341020653420106543102065431200653412006543210065423100652430106543210041653200461532004651320036541200365421005643210064153200645132006354120063542100654321006532410065341200653421006543210065431200654321006534210065432100654321006543120032654100362541003652410036541200365421005643210063254100635241006354120063542100654321006532401065341200652431006543210065431200654231006534210065324100654321006543210032654100461532004651320036541200365421005643210064153200645132006354120063542100654321006532401065241300652431006543210065421300654231006534210065214300654312006543210021654300261543002651430026541300265431005643210062154300625143006254130062543100654321006521430065241300652431006543210065421300654231006534210065432100653241006532140050643210560432104650321046530210465320104653210065043210645032106453021064532010645321006540321065430210654320106543210065432100654312006543102065413200654130206541032050643210560432104650321046530210465320104653210065043210645032106453021064532010645321006540321065430210654320106543210065432100654321006543201065423100654230106543210050643210560432104650132046510320465320104653210065043210645013206451032064532010645321006540132065410320654320106543210065410320654312006543102065413200654130206543210041653200461532004650321036541200365421004653210064153200645032106354120063542100645321006540321065341200653421006543210065431200654321006543210065432100654321006543120032654100362541003651402036541200465230104653210063254100635140206354120064523010645321006531402065341200654230106543210065431200654230106543201065423100654321006543210032654100362541004650213046520310465230104653210063254100645021306452031064523010645321006540213065420310654230106543210065410320654130206543102065413200654312006543210021654300261543002651430026541300265431004653210062154300625143006254130062543100645321006521430065241300652431006543210065421300654231006543210065432100654231006542130040653210460532104650321036540210365420103654210064053210645032106354021063542010635421006540321065340210653420106534210065430210654320106543210065432100654320106543021021654300261543002651430026541300265431003654210062154300625143006254130062543100635421006521430065241300652431006534210065421300654231006543210065432100654321006543120021654300261543002651430026541300265430102654310062154300625143006254130062543010625431006521430065241300652430106524310065421300654230106542310065432010654321006543210010654320160543201650432016540320165430201654320061054320615043206154032061543020615432006510432065140320651430206514320065410320654130206541320065431020654312006543210

theorem d7_iso0 : d7.isoRange 0 100 = true := by decide +kernel

theorem d7_iso1 : d7.isoRange 100 100 = true := by decide +kernel

theorem d7_iso2 : d7.isoRange 200 100 = true := by decide +kernel

theorem d7_iso3 : d7.isoRange 300 100 = true := by decide +kernel

theorem d7_iso4 : d7.isoRange 400 100 = true := by decide +kernel

theorem d7_iso5 : d7.isoRange 500 100 = true := by decide +kernel

theorem d7_iso6 : d7.isoRange 600 100 = true := by decide +kernel

theorem d7_iso7 : d7.isoRange 700 100 = true := by decide +kernel

theorem d7_iso8 : d7.isoRange 800 100 = true := by decide +kernel

theorem d7_iso9 : d7.isoRange 900 100 = true := by decide +kernel

theorem d7_iso10 : d7.isoRange 1000 44 = true := by decide +kernel

theorem d7_iso : ∀ c < d7.C, d7.isoCheck c = true := by
  intro c hc
  have hc' : c < 1044 := hc
  by_cases h0 : c < 100
  · exact d7.isoRange_spec d7_iso0 c (by omega) (by omega)
  by_cases h1 : c < 200
  · exact d7.isoRange_spec d7_iso1 c (by omega) (by omega)
  by_cases h2 : c < 300
  · exact d7.isoRange_spec d7_iso2 c (by omega) (by omega)
  by_cases h3 : c < 400
  · exact d7.isoRange_spec d7_iso3 c (by omega) (by omega)
  by_cases h4 : c < 500
  · exact d7.isoRange_spec d7_iso4 c (by omega) (by omega)
  by_cases h5 : c < 600
  · exact d7.isoRange_spec d7_iso5 c (by omega) (by omega)
  by_cases h6 : c < 700
  · exact d7.isoRange_spec d7_iso6 c (by omega) (by omega)
  by_cases h7 : c < 800
  · exact d7.isoRange_spec d7_iso7 c (by omega) (by omega)
  by_cases h8 : c < 900
  · exact d7.isoRange_spec d7_iso8 c (by omega) (by omega)
  by_cases h9 : c < 1000
  · exact d7.isoRange_spec d7_iso9 c (by omega) (by omega)
  exact d7.isoRange_spec d7_iso10 c (by omega) (by omega)

theorem d7_run0 : d7.runSteps [
  (1, (.leaf 0)),
  (2, (.leaf 1)),
  (5, (.leaf 1)),
  (3, (.unit 2 6 (.unit 2 12 (.unit 6 13 (.unit 6 15 (.unit 3 7 (.unit 3 19 (.unit 19 20 (.unit 19 44 (.unit 19 54 (.unit 7 16 (.unit 13 52 (.unit 15 40 (.unit 15 56 (.unit 16 41 (.unit 16 58 (.unit 44 68 (.unit 40 48 (.unit 40 65 (.unit 40 228 (.unit 56 51 (.unit 56 75 (.unit 56 182 (.unit 56 252 (.split 4 (.unit 7 14 (.unit 13 17 (.unit 13 36 (.unit 13 39 (.unit 39 45 (.unit 39 57 (.unit 39 161 (.unit 39 178 (.unit 36 42 (.unit 36 55 (.unit 36 176 (.leaf 20)))))))))))) (.unit 13 17 (.unit 13 36 (.unit 13 39 (.unit 39 45 (.unit 39 57 (.unit 39 161 (.unit 39 178 (.unit 36 42 (.unit 36 55 (.unit 36 176 (.leaf 20)))))))))))))))))))))))))))))))))))),
  (4, (.unit 2 6 (.unit 2 12 (.unit 6 13 (.unit 6 15 (.leaf 4)))))),
  (6, (.leaf 2)),
  (12, (.leaf 5)),
  (50, (.unit 50 51 (.unit 50 174 (.unit 12 13 (.unit 12 15 (.unit 12 19 (.unit 12 35 (.unit 12 38 (.unit 35 40 (.unit 3 7 (.unit 7 16 (.unit 19 20 (.unit 19 54 (.unit 51 52 (.unit 51 56 (.unit 51 74 (.unit 51 175 (.unit 51 177 (.unit 51 226 (.leaf 15)))))))))))))))))))),
  (7, (.leaf 3)),
  (8, (.unit 6 13 (.unit 6 15 (.unit 8 9 (.unit 8 17 (.unit 8 74 (.unit 74 75 (.unit 17 27 (.unit 17 42 (.unit 17 48 (.unit 17 57 (.unit 13 52 (.unit 15 40 (.unit 15 56 (.unit 75 80 (.unit 75 108 (.unit 75 258 (.unit 48 62 (.unit 48 70 (.unit 48 172 (.unit 48 230 (.unit 48 248 (.unit 42 66 (.unit 52 51 (.unit 52 55 (.unit 52 58 (.unit 52 178 (.unit 52 228 (.unit 230 236 (.unit 230 249 (.unit 230 255 (.unit 230 332 (.unit 230 281 (.unit 178 229 (.unit 178 253 (.unit 74 77 (.unit 74 204 (.unit 74 244 (.unit 204 324 (.unit 9 18 (.unit 9 21 (.unit 50 174 (.unit 174 226 (.unit 226 252 (.unit 324 435 (.unit 324 629 (.unit 253 259 (.unit 253 313 (.unit 253 65 (.unit 253 326 (.unit 253 355 (.unit 253 410 (.unit 230 231 (.unit 230 242 (.unit 230 266 (.unit 258 260 (.unit 258 262 (.unit 258 240 (.unit 258 282 (.unit 258 318 (.unit 258 352 (.unit 258 390 (.unit 258 412 (.unit 258 416 (.unit 229 227 (.unit 229 233 (.unit 229 235 (.unit 229 41 (.unit 229 176 (.unit 229 247 (.unit 229 279 (.unit 229 250 (.unit 229 256 (.unit 229 325 (.leaf 324))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),
  (11, (.unit 4 13 (.unit 4 35 (.unit 35 40 (.unit 6 15 (.unit 11 14 (.unit 11 34 (.unit 11 36 (.unit 13 52 (.unit 36 41 (.unit 36 42 (.unit 36 55 (.unit 36 176 (.unit 176 229 (.unit 176 245 (.unit 42 66 (.unit 14 18 (.unit 14 37 (.unit 37 43 (.unit 7 16 (.unit 7 20 (.unit 7 54 (.unit 55 59 (.unit 55 78 (.unit 54 58 (.leaf 16)))))))))))))))))))))))))),
  (13, (.leaf 6)),
  (15, (.leaf 6)),
  (19, (.leaf 3)),
  (35, (.unit 12 38 (.unit 12 51 (.unit 50 174 (.unit 174 226 (.unit 35 36 (.unit 35 40 (.unit 35 54 (.unit 35 160 (.unit 35 175 (.unit 51 52 (.unit 51 56 (.unit 51 177 (.leaf 38)))))))))))))),
  (38, (.unit 12 51 (.unit 50 174 (.unit 174 226 (.unit 38 40 (.unit 38 44 (.unit 38 56 (.unit 38 160 (.unit 38 177 (.leaf 51)))))))))),
  (51, (.leaf 50)),
  (174, (.leaf 50)),
  (9, (.unit 7 16 (.unit 8 17 (.unit 9 10 (.unit 9 18 (.unit 9 21 (.unit 9 77 (.unit 16 41 (.unit 16 53 (.unit 16 58 (.unit 53 59 (.leaf 21)))))))))))),
  (14, (.unit 7 16 (.unit 7 20 (.unit 7 54 (.unit 35 40 (.leaf 11)))))),
  (16, (.leaf 7)),
  (17, (.leaf 8)),
  (20, (.unit 7 54 (.leaf 19))),
  (26, (.unit 26 27 (.unit 26 65 (.unit 26 408 (.unit 408 409 (.unit 17 57 (.unit 20 58 (.unit 27 28 (.unit 27 29 (.unit 27 66 (.unit 27 70 (.unit 27 80 (.unit 27 411 (.unit 57 59 (.unit 57 52 (.unit 57 76 (.unit 57 183 (.unit 57 230 (.unit 57 258 (.split 40 (.split 56 (.unit 65 98 (.unit 65 105 (.unit 65 195 (.unit 65 234 (.unit 65 253 (.split 39 (.split 54 (.split 226 (.split 41 (.split 228 (.split 252 (.unit 409 410 (.unit 409 412 (.unit 409 414 (.unit 409 416 (.unit 409 610 (.unit 409 629 (.unit 258 332 (.split 177 (.split 178 (.unit 253 255 (.unit 253 259 (.unit 253 281 (.unit 253 313 (.unit 253 326 (.unit 253 355 (.unit 230 231 (.unit 230 236 (.unit 230 48 (.unit 230 242 (.unit 230 266 (.unit 230 249 (.unit 258 260 (.unit 258 262 (.unit 258 244 (.unit 258 240 (.unit 258 282 (.unit 258 318 (.unit 258 352 (.unit 258 75 (.unit 258 390 (.unit 98 111 (.unit 70 71 (.unit 70 68 (.unit 70 72 (.unit 70 45 (.unit 70 83 (.unit 70 86 (.unit 70 100 (.unit 70 106 (.unit 70 123 (.unit 70 200 (.leaf 80))))))))))))))))))))))))))))))))) (.unit 258 259 (.unit 258 260 (.unit 258 262 (.unit 258 244 (.unit 258 240 (.unit 258 266 (.unit 258 282 (.unit 258 318 (.unit 258 352 (.unit 258 75 (.unit 258 390 (.unit 98 111 (.leaf 80)))))))))))))) (.unit 252 254 (.unit 252 280 (.unit 252 312 (.unit 252 324 (.unit 252 350 (.unit 252 626 (.unit 629 630 (.unit 629 634 (.unit 629 632 (.unit 629 650 (.unit 629 656 (.unit 629 698 (.unit 629 717 (.unit 610 612 (.leaf 626))))))))))))))))))))))) (.unit 56 68 (.unit 56 75 (.unit 56 182 (.unit 234 236 (.unit 234 262 (.unit 234 302 (.unit 234 315 (.unit 234 326 (.unit 234 355 (.unit 105 106 (.unit 105 109 (.unit 105 127 (.unit 105 313 (.unit 98 111 (.unit 80 81 (.unit 80 83 (.unit 80 259 (.unit 68 82 (.unit 68 254 (.leaf 252))))))))))))))))))))) (.unit 56 68 (.unit 56 75 (.unit 56 182 (.unit 56 252 (.unit 226 227 (.unit 226 240 (.unit 226 244 (.unit 226 274 (.unit 411 412 (.unit 411 416 (.unit 411 420 (.unit 411 435 (.unit 411 450 (.unit 80 81 (.unit 80 83 (.unit 80 109 (.unit 80 111 (.unit 80 259 (.unit 80 262 (.unit 258 260 (.unit 258 266 (.unit 258 178 (.unit 258 282 (.unit 258 318 (.unit 258 332 (.unit 258 352 (.unit 258 410 (.unit 258 390 (.unit 258 629 (.leaf 253))))))))))))))))))))))))))))))) (.unit 16 18 (.unit 16 21 (.unit 16 53 (.unit 16 227 (.unit 53 179 (.unit 53 241 (.leaf 41)))))))) (.leaf 174)) (.leaf 19)) (.unit 57 108 (.leaf 39)))))))) (.unit 15 226 (.unit 51 54 (.unit 51 175 (.unit 51 177 (.unit 38 44 (.unit 38 160 (.unit 160 182 (.leaf 56))))))))) (.unit 15 56 (.unit 15 226 (.unit 38 44 (.unit 38 160 (.unit 38 177 (.leaf 35)))))))))))))))))))))))))),
  (34, (.unit 11 36 (.unit 35 40 (.unit 34 37 (.unit 34 156 (.unit 34 158 (.unit 158 163 (.unit 158 164 (.unit 158 181 (.unit 37 43 (.unit 37 64 (.unit 37 159 (.unit 159 165 (.unit 159 194 (.unit 194 301 (.unit 165 197 (.unit 164 196 (.unit 14 18 (.unit 14 41 (.unit 14 55 (.unit 181 247 (.unit 43 63 (.unit 43 67 (.unit 43 185 (.unit 163 173 (.unit 163 233 (.unit 64 97 (.unit 9 21 (.unit 18 59 (.split 157 (.unit 157 162 (.unit 157 180 (.unit 180 184 (.unit 180 232 (.unit 180 246 (.unit 246 260 (.split 42 (.unit 164 168 (.unit 164 192 (.unit 164 300 (.unit 300 319 (.unit 192 304 (.unit 168 201 (.unit 43 47 (.unit 47 73 (.unit 42 66 (.unit 67 101 (.unit 67 110 (.unit 67 237 (.unit 67 261 (.split 176 (.unit 181 403 (.unit 176 229 (.unit 176 245 (.unit 300 545 (.unit 300 608 (.unit 247 421 (.split 25 (.unit 25 28 (.unit 25 69 (.unit 233 314 (.unit 233 329 (.unit 67 85 (.unit 28 71 (.unit 28 83 (.split 161 (.unit 161 183 (.unit 196 303 (.unit 185 251 (.split 39 (.split 70 (.split 49 (.unit 49 231 (.unit 49 250 (.unit 231 179 (.unit 231 257 (.unit 231 333 (.unit 231 283 (.unit 185 191 (.unit 185 211 (.unit 185 405 (.unit 179 259 (.split 48 (.split 46 (.unit 168 202 (.unit 168 354 (.split 22 (.unit 47 126 (.unit 47 169 (.unit 47 287 (.unit 169 203 (.unit 126 130 (.unit 22 61 (.unit 191 265 (.unit 61 84 (.unit 61 243 (.unit 61 290 (.leaf 243))))))))))) (.leaf 22)))) (.unit 71 84 (.unit 71 87 (.unit 71 107 (.unit 71 112 (.unit 71 124 (.unit 71 264 (.unit 71 422 (.leaf 46))))))))) (.unit 17 57 (.unit 49 61 (.unit 49 99 (.unit 99 78 (.unit 99 112 (.unit 99 330 (.unit 99 413 (.unit 247 287 (.unit 247 388 (.unit 388 394 (.unit 388 454 (.unit 388 557 (.unit 191 265 (.unit 61 22 (.unit 61 84 (.unit 61 243 (.unit 61 290 (.leaf 243))))))))))))))))))))))))))))) (.unit 71 46 (.unit 71 84 (.unit 71 87 (.unit 71 107 (.unit 71 112 (.unit 71 124 (.unit 71 257 (.unit 71 264 (.unit 71 283 (.unit 71 422 (.unit 168 202 (.unit 168 354 (.unit 47 191 (.unit 18 78 (.unit 247 287 (.unit 247 388 (.unit 97 405 (.leaf 49))))))))))))))))))) (.unit 71 49 (.unit 71 46 (.unit 71 84 (.unit 71 87 (.unit 71 107 (.unit 71 112 (.unit 71 124 (.unit 71 257 (.unit 71 264 (.unit 71 283 (.unit 71 422 (.unit 168 202 (.unit 168 354 (.unit 47 191 (.unit 49 231 (.unit 49 250 (.unit 231 179 (.unit 231 333 (.unit 185 211 (.unit 185 405 (.unit 179 259 (.split 48 (.unit 48 62 (.unit 48 172 (.unit 48 230 (.unit 48 248 (.unit 192 193 (.unit 192 298 (.unit 192 536 (.unit 536 558 (.unit 298 310 (.unit 193 305 (.unit 172 236 (.split 68 (.unit 70 65 (.unit 70 72 (.unit 70 57 (.unit 70 58 (.unit 70 45 (.unit 70 86 (.unit 70 27 (.unit 70 100 (.unit 70 106 (.unit 70 111 (.unit 70 123 (.unit 70 200 (.unit 70 255 (.unit 70 262 (.unit 70 281 (.unit 70 416 (.unit 248 228 (.unit 248 182 (.unit 248 332 (.leaf 230)))))))))))))))))))) (.unit 20 58 (.unit 70 65 (.unit 70 72 (.unit 70 57 (.unit 70 45 (.unit 70 86 (.unit 70 27 (.unit 70 100 (.unit 70 106 (.unit 70 111 (.unit 70 123 (.unit 70 200 (.unit 70 255 (.unit 70 262 (.unit 70 281 (.unit 70 416 (.unit 248 228 (.unit 248 182 (.unit 248 332 (.leaf 230)))))))))))))))))))))))))))))))) (.unit 17 57 (.unit 49 61 (.unit 49 99 (.unit 99 78 (.unit 99 330 (.unit 99 413 (.unit 247 287 (.unit 247 388 (.unit 388 394 (.unit 388 454 (.unit 388 557 (.unit 191 265 (.unit 61 22 (.unit 61 243 (.unit 61 290 (.unit 265 339 (.leaf 243)))))))))))))))))))))))))))))))))))))))) (.unit 161 160 (.unit 161 167 (.unit 161 171 (.unit 161 187 (.unit 233 354 (.unit 233 307 (.unit 233 405 (.unit 187 255 (.unit 171 189 (.unit 171 199 (.unit 171 235 (.unit 235 263 (.unit 235 316 (.unit 235 327 (.unit 235 357 (.unit 199 213 (.unit 199 353 (.unit 307 337 (.unit 167 200 (.unit 201 203 (.unit 201 214 (.unit 201 217 (.unit 201 309 (.unit 201 317 (.unit 201 322 (.unit 201 358 (.unit 201 623 (.unit 213 338 (.unit 213 362 (.unit 213 372 (.unit 217 373 (.unit 214 339 (.unit 160 182 (.unit 13 52 (.leaf 39))))))))))))))))))))))))))))))))))))))) (.unit 161 183 (.unit 42 62 (.unit 176 175 (.unit 176 52 (.unit 174 226 (.split 39 (.unit 161 160 (.unit 161 167 (.unit 161 171 (.unit 161 187 (.unit 187 255 (.unit 171 189 (.unit 171 199 (.unit 171 235 (.unit 235 263 (.unit 235 303 (.unit 235 316 (.unit 235 327 (.unit 235 357 (.unit 199 213 (.unit 199 307 (.unit 199 353 (.unit 167 200 (.unit 162 172 (.unit 162 195 (.unit 195 182 (.unit 195 65 (.unit 195 302 (.unit 195 313 (.unit 172 170 (.unit 172 48 (.unit 172 224 (.unit 172 236 (.unit 224 308 (.unit 200 70 (.unit 200 321 (.unit 200 356 (.unit 236 234 (.unit 236 230 (.unit 236 238 (.unit 236 188 (.unit 236 264 (.unit 236 268 (.unit 236 334 (.unit 236 330 (.unit 236 336 (.unit 236 406 (.unit 236 612 (.unit 71 49 (.unit 71 46 (.unit 71 84 (.unit 71 87 (.unit 71 107 (.unit 71 112 (.unit 71 124 (.unit 71 257 (.unit 71 283 (.unit 71 422 (.leaf 189))))))))))))))))))))))))))))))))))))))))))))))))))))) (.leaf 39))))))))))))))) (.leaf 25)))))))) (.unit 36 161 (.unit 161 183 (.unit 196 303 (.unit 196 314 (.unit 176 175 (.unit 176 52 (.unit 176 229 (.unit 176 245 (.unit 42 62 (.leaf 55)))))))))))))))))))))))) (.unit 17 57 (.unit 36 161 (.unit 36 176 (.unit 181 300 (.unit 181 403 (.unit 300 319 (.unit 176 229 (.unit 176 245 (.leaf 42)))))))))))))))) (.unit 157 162 (.unit 157 180 (.unit 36 42 (.unit 36 176 (.unit 181 300 (.unit 164 192 (.unit 192 304 (.unit 176 229 (.unit 176 245 (.unit 42 66 (.unit 67 73 (.unit 67 101 (.unit 67 110 (.unit 67 237 (.unit 67 261 (.unit 300 319 (.unit 43 47 (.unit 162 172 (.unit 162 184 (.unit 162 195 (.unit 162 232 (.split 52 (.split 160 (.unit 162 167 (.unit 167 200 (.unit 160 182 (.unit 195 302 (.unit 195 313 (.split 175 (.unit 180 246 (.unit 174 226 (.split 54 (.unit 180 402 (.unit 402 404 (.split 58 (.unit 184 236 (.unit 184 250 (.unit 184 260 (.split 25 (.unit 64 403 (.unit 25 28 (.unit 25 69 (.unit 67 85 (.unit 67 421 (.unit 28 71 (.unit 28 83 (.split 170 (.unit 170 188 (.unit 170 198 (.unit 170 234 (.unit 234 228 (.unit 234 262 (.unit 234 65 (.unit 234 315 (.unit 234 326 (.unit 234 355 (.unit 195 210 (.unit 195 607 (.split 186 (.unit 232 328 (.unit 186 254 (.split 48 (.unit 172 190 (.unit 172 224 (.unit 172 306 (.unit 198 212 (.unit 198 68 (.unit 198 351 (.unit 188 256 (.unit 232 349 (.unit 306 336 (.unit 212 213 (.unit 212 82 (.unit 212 360 (.unit 212 370 (.unit 190 60 (.unit 190 238 (.unit 190 264 (.unit 190 366 (.unit 224 308 (.unit 48 70 (.unit 200 201 (.unit 200 202 (.unit 200 183 (.unit 200 216 (.unit 200 316 (.unit 200 321 (.unit 200 356 (.unit 200 622 (.unit 315 312 (.unit 315 432 (.unit 315 105 (.unit 315 552 (.unit 315 616 (.unit 315 638 (.unit 616 660 (.unit 552 597 (.unit 552 658 (.unit 321 322 (.unit 321 318 (.unit 321 344 (.unit 321 372 (.unit 321 477 (.unit 321 111 (.unit 321 560 (.unit 321 617 (.unit 616 610 (.unit 616 414 (.unit 616 800 (.unit 552 553 (.unit 552 550 (.unit 552 554 (.unit 552 558 (.unit 552 325 (.unit 552 586 (.unit 552 673 (.unit 366 444 (.unit 366 657 (.unit 586 741 (.unit 245 244 (.unit 245 249 (.unit 245 259 (.unit 245 279 (.unit 245 75 (.unit 245 385 (.unit 245 412 (.unit 245 544 (.unit 366 367 (.unit 366 368 (.unit 366 288 (.unit 366 428 (.unit 366 127 (.unit 366 646 (.unit 370 480 (.leaf 336))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.unit 17 57 (.leaf 48))))) (.unit 160 161 (.unit 160 166 (.unit 166 44 (.unit 166 348 (.leaf 186))))))))))))))))) (.unit 160 161 (.unit 160 166 (.unit 160 186 (.unit 186 254 (.unit 166 44 (.unit 166 198 (.unit 166 348 (.unit 348 351 (.unit 198 315 (.leaf 170)))))))))))))))))) (.leaf 25))))) (.unit 20 27 (.unit 20 45 (.unit 20 68 (.unit 54 77 (.unit 54 186 (.unit 54 227 (.unit 54 274 (.unit 402 403 (.unit 402 420 (.unit 246 250 (.unit 246 260 (.unit 246 328 (.unit 59 71 (.unit 229 228 (.unit 229 231 (.unit 229 235 (.unit 229 178 (.unit 229 242 (.unit 229 259 (.unit 229 255 (.unit 229 279 (.unit 229 256 (.unit 229 325 (.unit 229 282 (.unit 229 412 (.unit 232 236 (.unit 232 349 (.unit 232 306 (.unit 232 607 (.unit 167 199 (.unit 16 53 (.unit 227 254 (.leaf 58)))))))))))))))))))))))))))))))))))) (.leaf 19)))) (.unit 51 56 (.unit 35 54 (.unit 180 246 (.unit 176 179 (.unit 176 183 (.unit 176 276 (.unit 185 251 (.unit 179 231 (.unit 179 259 (.unit 231 257 (.unit 231 333 (.unit 231 283 (.unit 174 177 (.unit 174 226 (.leaf 175))))))))))))))))))))) (.unit 38 56 (.unit 38 177 (.unit 174 226 (.unit 35 54 (.unit 35 175 (.unit 180 246 (.unit 180 402 (.unit 402 404 (.unit 160 161 (.unit 160 166 (.unit 160 170 (.unit 160 182 (.unit 160 186 (.unit 54 58 (.unit 177 178 (.unit 177 228 (.unit 177 252 (.unit 184 236 (.unit 184 250 (.unit 184 260 (.unit 184 313 (.unit 186 188 (.unit 186 207 (.unit 186 254 (.unit 186 350 (.unit 182 183 (.unit 182 198 (.unit 182 205 (.unit 182 234 (.unit 182 248 (.unit 182 312 (.leaf 252))))))))))))))))))))))))))))))))) (.unit 176 175 (.unit 176 179 (.unit 176 183 (.unit 176 276 (.unit 55 54 (.unit 55 69 (.unit 55 78 (.unit 55 96 (.unit 55 187 (.unit 233 314 (.unit 233 329 (.unit 97 126 (.unit 97 307 (.unit 97 405 (.unit 185 251 (.unit 247 421 (.unit 126 130 (.unit 187 255 (.unit 96 109 (.unit 180 246 (.unit 180 402 (.unit 402 404 (.unit 51 56 (.unit 51 177 (.unit 51 226 (.unit 179 231 (.unit 179 259 (.unit 231 257 (.unit 231 333 (.unit 231 283 (.unit 13 39 (.leaf 52))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (0 ||| 2 ^ 0) = some 0x4000000000000000000000000000000c004c041bfbff := by decide +kernel

theorem d7_run1 : d7.runSteps [
  (36, (.unit 13 52 (.leaf 11))),
  (39, (.unit 13 52 (.unit 39 41 (.unit 39 45 (.unit 39 57 (.unit 39 161 (.unit 39 178 (.unit 52 55 (.unit 52 58 (.unit 52 75 (.unit 52 228 (.unit 17 27 (.unit 17 42 (.unit 17 48 (.unit 36 176 (.unit 16 18 (.unit 16 21 (.unit 16 53 (.unit 53 59 (.leaf 41)))))))))))))))))))),
  (40, (.unit 15 52 (.unit 15 56 (.unit 38 44 (.unit 38 160 (.unit 38 177 (.unit 174 226 (.leaf 35)))))))),
  (44, (.unit 19 54 (.unit 38 56 (.unit 38 177 (.unit 174 226 (.unit 44 45 (.unit 44 68 (.unit 44 120 (.unit 44 166 (.unit 44 186 (.unit 44 273 (.unit 177 228 (.unit 177 252 (.unit 273 275 (.unit 273 350 (.unit 68 69 (.unit 68 70 (.unit 68 82 (.unit 68 96 (.unit 68 105 (.unit 68 121 (.unit 68 198 (.unit 68 232 (.unit 68 254 (.unit 186 188 (.unit 186 207 (.unit 45 46 (.unit 45 167 (.unit 45 187 (.unit 167 200 (.unit 252 258 (.unit 252 312 (.unit 252 324 (.unit 252 409 (.unit 120 348 (.unit 348 351 (.unit 54 55 (.unit 54 58 (.unit 54 77 (.unit 54 227 (.unit 227 229 (.unit 227 175 (.unit 227 241 (.unit 227 246 (.unit 227 278 (.leaf 77)))))))))))))))))))))))))))))))))))))))))))))),
  (52, (.unit 15 56 (.unit 51 54 (.unit 51 175 (.unit 51 177 (.unit 51 226 (.unit 52 53 (.unit 52 55 (.unit 52 57 (.unit 52 65 (.unit 52 58 (.unit 52 75 (.unit 52 176 (.unit 52 178 (.unit 52 228 (.unit 52 240 (.leaf 226))))))))))))))))),
  (54, (.leaf 19)),
  (56, (.unit 38 160 (.unit 38 177 (.unit 51 175 (.unit 51 226 (.unit 160 182 (.leaf 56))))))),
  (74, (.unit 74 75 (.unit 74 77 (.unit 74 204 (.unit 74 244 (.unit 17 57 (.unit 204 324 (.unit 75 76 (.unit 75 78 (.unit 75 80 (.unit 75 82 (.unit 75 96 (.unit 75 98 (.unit 75 108 (.unit 75 205 (.unit 75 245 (.unit 75 248 (.unit 75 258 (.unit 57 59 (.unit 57 66 (.unit 57 70 (.unit 57 183 (.unit 57 230 (.unit 108 109 (.unit 108 332 (.unit 77 89 (.unit 77 207 (.unit 77 246 (.unit 77 278 (.unit 89 90 (.unit 76 81 (.unit 76 100 (.unit 76 114 (.unit 76 249 (.unit 76 266 (.unit 230 231 (.unit 230 228 (.unit 230 236 (.unit 230 48 (.unit 230 178 (.unit 230 242 (.unit 230 255 (.unit 230 281 (.unit 230 410 (.unit 98 65 (.unit 98 111 (.leaf 26))))))))))))))))))))))))))))))))))))))))))))))),
  (157, (.unit 157 158 (.unit 157 162 (.unit 157 180 (.unit 180 184 (.unit 180 232 (.unit 180 246 (.unit 162 172 (.unit 162 195 (.unit 34 37 (.unit 34 156 (.unit 156 159 (.unit 37 43 (.leaf 158)))))))))))))),
  (160, (.unit 38 177 (.unit 174 226 (.unit 160 161 (.unit 160 162 (.unit 160 166 (.unit 160 170 (.unit 160 182 (.unit 160 186 (.unit 54 58 (.unit 44 45 (.unit 44 68 (.unit 44 273 (.unit 177 178 (.unit 177 228 (.unit 177 252 (.unit 39 41 (.unit 39 57 (.unit 273 275 (.unit 273 350 (.leaf 186))))))))))))))))))))),
  (175, (.unit 174 177 (.unit 174 226 (.unit 175 176 (.unit 175 178 (.unit 175 180 (.unit 175 182 (.unit 175 227 (.unit 175 228 (.unit 175 244 (.unit 175 274 (.unit 54 55 (.unit 54 58 (.unit 54 68 (.unit 54 77 (.unit 54 186 (.leaf 160))))))))))))))))),
  (177, (.unit 174 226 (.unit 177 178 (.unit 177 182 (.unit 177 186 (.unit 177 204 (.unit 177 228 (.unit 177 252 (.unit 177 273 (.unit 44 45 (.unit 44 68 (.unit 44 120 (.unit 44 166 (.leaf 160)))))))))))))),
  (226, (.leaf 174)),
  (272, (.unit 272 273 (.unit 272 274 (.unit 226 228 (.unit 226 252 (.unit 274 275 (.unit 274 276 (.unit 274 278 (.unit 274 280 (.unit 274 350 (.unit 274 402 (.unit 274 411 (.unit 402 404 (.unit 273 348 (.unit 273 570 (.unit 570 572 (.unit 348 351 (.unit 44 68 (.split 58 (.unit 280 281 (.unit 280 282 (.unit 280 288 (.unit 280 355 (.unit 280 412 (.unit 280 435 (.unit 280 627 (.split 45 (.unit 275 279 (.unit 275 416 (.unit 45 70 (.split 186 (.unit 348 349 (.unit 348 620 (.unit 350 359 (.unit 160 182 (.unit 350 352 (.unit 350 607 (.unit 186 254 (.unit 254 255 (.unit 254 256 (.unit 254 260 (.unit 254 227 (.unit 254 262 (.unit 254 313 (.unit 254 325 (.unit 254 414 (.unit 254 315 (.unit 254 328 (.unit 227 229 (.split 178 (.unit 275 277 (.split 188 (.split 207 (.unit 207 208 (.unit 207 212 (.unit 207 77 (.unit 9 18 (.unit 9 21 (.unit 278 420 (.unit 74 75 (.unit 77 78 (.unit 77 82 (.unit 359 361 (.unit 359 439 (.unit 359 632 (.unit 328 336 (.unit 328 232 (.unit 607 612 (.unit 349 356 (.unit 208 213 (.unit 208 187 (.unit 208 329 (.unit 208 330 (.split 55 (.split 204 (.unit 204 324 (.unit 572 717 (.unit 359 360 (.unit 359 370 (.unit 359 376 (.unit 359 486 (.unit 359 576 (.unit 359 672 (.unit 359 712 (.unit 212 205 (.unit 212 198 (.unit 212 216 (.unit 212 220 (.unit 220 378 (.unit 370 372 (.unit 370 480 (.unit 370 660 (.leaf 376)))))))))))))))))) (.unit 74 244 (.unit 278 286 (.unit 278 450 (.unit 286 290 (.unit 244 258 (.unit 258 332 (.unit 207 219 (.unit 207 571 (.unit 348 166 (.unit 348 120 (.leaf 120)))))))))))) (.unit 232 236 (.unit 187 189 (.unit 187 161 (.unit 187 199 (.unit 187 233 (.unit 36 41 (.unit 36 42 (.unit 36 176 (.unit 14 37 (.unit 37 43 (.unit 161 183 (.unit 78 83 (.unit 78 109 (.leaf 55))))))))))))))))))))))))))))))))))) (.unit 186 187 (.unit 186 198 (.unit 186 232 (.unit 607 612 (.unit 607 632 (.unit 349 356 (.unit 351 360 (.unit 351 432 (.unit 351 638 (.unit 620 622 (.unit 620 712 (.unit 432 433 (.unit 432 446 (.unit 432 487 (.unit 432 658 (.unit 432 718 (.leaf 207)))))))))))))))))) (.unit 45 46 (.unit 45 69 (.unit 277 283 (.unit 277 418 (.unit 256 264 (.unit 256 316 (.unit 256 329 (.unit 256 360 (.unit 279 357 (.unit 279 422 (.unit 351 356 (.unit 351 432 (.unit 351 638 (.unit 432 433 (.unit 432 446 (.unit 432 487 (.unit 432 658 (.unit 432 718 (.leaf 360))))))))))))))))))))) (.unit 39 41 (.unit 39 57 (.unit 39 161 (.unit 161 183 (.leaf 178)))))))))))))))))))))))) (.unit 44 120 (.unit 44 166 (.unit 160 170 (.unit 160 182 (.unit 350 359 (.unit 166 167 (.unit 166 198 (.leaf 186)))))))))))) (.unit 39 41 (.unit 39 57 (.unit 39 178 (.unit 275 279 (.unit 275 416 (.unit 44 120 (.unit 44 166 (.unit 44 186 (.unit 348 349 (.unit 348 571 (.unit 348 620 (.unit 350 359 (.unit 571 573 (.unit 571 712 (.unit 160 182 (.unit 350 352 (.unit 350 607 (.unit 186 254 (.unit 254 255 (.unit 254 256 (.unit 254 260 (.unit 254 227 (.unit 254 262 (.unit 254 313 (.unit 254 325 (.unit 254 414 (.unit 254 315 (.unit 254 328 (.unit 573 718 (.unit 227 229 (.unit 166 167 (.unit 166 198 (.unit 620 622 (.unit 620 638 (.leaf 45))))))))))))))))))))))))))))))))))))))))))) (.unit 20 21 (.unit 20 25 (.unit 20 27 (.unit 20 45 (.unit 20 55 (.unit 276 282 (.unit 276 412 (.unit 54 77 (.unit 54 180 (.unit 54 186 (.unit 54 227 (.unit 411 416 (.unit 275 279 (.unit 275 281 (.unit 275 355 (.unit 350 359 (.unit 350 627 (.unit 278 288 (.unit 278 420 (.unit 16 18 (.unit 16 41 (.unit 16 53 (.unit 53 59 (.leaf 58)))))))))))))))))))))))))))))))))))))))))))] 0x4000000000000000000000000000000c004c041bfbff = some 0x1000000000004000000000002c001200000000000000000000400015c11dc041bfbff := by decide +kernel

theorem d7_run2 : d7.runSteps [
  (10, (.unit 9 18 (.unit 9 21 (.leaf 10)))),
  (18, (.leaf 9)),
  (21, (.leaf 9)),
  (23, (.leaf 23)),
  (25, (.leaf 25)),
  (27, (.unit 17 57 (.unit 20 58 (.unit 26 65 (.unit 26 408 (.unit 408 409 (.leaf 27))))))),
  (37, (.unit 14 41 (.unit 14 55 (.leaf 34)))),
  (41, (.unit 16 53 (.unit 16 58 (.unit 53 59 (.leaf 41))))),
  (42, (.unit 17 57 (.unit 36 55 (.unit 36 176 (.leaf 42))))),
  (45, (.unit 20 58 (.unit 39 57 (.unit 39 178 (.unit 44 68 (.unit 44 186 (.unit 160 182 (.leaf 45)))))))),
  (48, (.unit 17 57 (.leaf 48))),
  (53, (.unit 16 58 (.leaf 53))),
  (55, (.unit 20 58 (.unit 36 176 (.leaf 55)))),
  (57, (.unit 17 75 (.unit 39 161 (.unit 39 178 (.unit 160 182 (.unit 161 183 (.leaf 57))))))),
  (58, (.unit 20 68 (.unit 54 77 (.unit 54 186 (.unit 54 227 (.unit 160 182 (.unit 74 75 (.leaf 58)))))))),
  (65, (.leaf 26)),
  (68, (.leaf 44)),
  (75, (.leaf 74)),
  (77, (.unit 74 244 (.leaf 77))),
  (104, (.leaf 104)),
  (120, (.leaf 120)),
  (156, (.unit 34 158 (.unit 157 162 (.unit 157 180 (.unit 160 182 (.unit 158 181 (.unit 37 43 (.leaf 156)))))))),
  (158, (.unit 157 162 (.unit 157 180 (.unit 160 182 (.leaf 158))))),
  (161, (.unit 39 178 (.unit 160 182 (.leaf 161)))),
  (162, (.leaf 157)),
  (166, (.unit 160 182 (.leaf 166))),
  (170, (.unit 160 182 (.unit 160 186 (.leaf 170)))),
  (176, (.unit 175 228 (.leaf 176))),
  (178, (.unit 175 228 (.unit 177 252 (.leaf 178)))),
  (180, (.leaf 157)),
  (182, (.leaf 160)),
  (186, (.unit 177 228 (.unit 177 252 (.leaf 186)))),
  (204, (.unit 74 244 (.leaf 204))),
  (227, (.unit 175 228 (.leaf 227))),
  (228, (.unit 175 244 (.unit 226 240 (.unit 226 252 (.unit 226 274 (.unit 240 258 (.leaf 228))))))),
  (240, (.unit 226 252 (.leaf 240))),
  (244, (.unit 226 252 (.leaf 244))),
  (252, (.unit 226 274 (.leaf 252))),
  (273, (.unit 272 274 (.leaf 273))),
  (274, (.leaf 272)),
  (408, (.leaf 408)),
  (22, (.leaf 10)),
  (24, (.unit 23 76 (.leaf 24))),
  (28, (.unit 18 59 (.unit 25 64 (.unit 25 69 (.unit 37 43 (.unit 27 66 (.unit 27 70 (.leaf 28)))))))),
  (29, (.unit 23 62 (.unit 23 76 (.unit 27 66 (.unit 27 70 (.leaf 29)))))),
  (43, (.unit 18 59 (.leaf 37))),
  (46, (.unit 21 59 (.unit 45 70 (.leaf 46)))),
  (49, (.unit 18 59 (.leaf 49))),
  (59, (.unit 21 60 (.unit 21 82 (.unit 18 78 (.leaf 53))))),
  (60, (.leaf 60)),
  (62, (.unit 23 76 (.unit 42 66 (.unit 48 70 (.leaf 62))))),
  (64, (.unit 25 69 (.unit 37 181 (.leaf 64)))),
  (66, (.unit 27 70 (.unit 27 80 (.unit 42 183 (.unit 42 245 (.leaf 66)))))),
  (69, (.leaf 25)),
  (70, (.unit 27 80 (.unit 45 188 (.unit 45 275 (.unit 273 350 (.unit 48 172 (.unit 48 230 (.unit 48 248 (.leaf 70))))))))),
  (76, (.leaf 23)),
  (78, (.unit 77 82 (.unit 77 207 (.unit 77 246 (.unit 77 278 (.unit 204 324 (.leaf 78))))))),
  (80, (.unit 53 179 (.unit 53 241 (.unit 240 258 (.leaf 80))))),
  (82, (.unit 77 207 (.unit 77 246 (.unit 77 278 (.unit 204 324 (.leaf 82)))))),
  (89, (.leaf 89)),
  (96, (.leaf 96)),
  (98, (.leaf 98)),
  (105, (.leaf 104)),
  (108, (.unit 104 312 (.leaf 108))),
  (121, (.leaf 120)),
  (159, (.leaf 156)),
  (163, (.unit 158 164 (.unit 158 181 (.unit 164 196 (.leaf 163))))),
  (164, (.unit 158 181 (.leaf 164))),
  (167, (.unit 161 183 (.unit 166 198 (.unit 166 348 (.unit 273 275 (.unit 273 350 (.unit 348 351 (.leaf 167)))))))),
  (171, (.unit 161 183 (.unit 161 187 (.leaf 171)))),
  (172, (.unit 162 184 (.unit 162 195 (.unit 162 232 (.unit 170 188 (.unit 170 198 (.unit 170 234 (.leaf 172)))))))),
  (179, (.unit 53 241 (.unit 240 258 (.leaf 179)))),
  (181, (.leaf 158)),
  (183, (.leaf 161)),
  (184, (.unit 162 195 (.unit 162 232 (.unit 180 246 (.leaf 184))))),
  (187, (.leaf 187)),
  (188, (.unit 170 198 (.unit 170 234 (.unit 186 254 (.leaf 188))))),
  (195, (.unit 162 232 (.leaf 195))),
  (198, (.leaf 166)),
  (205, (.unit 204 207 (.unit 204 324 (.leaf 205)))),
  (207, (.unit 186 254 (.unit 204 324 (.leaf 207)))),
  (229, (.unit 176 245 (.unit 227 241 (.unit 227 246 (.unit 227 254 (.unit 227 278 (.unit 240 258 (.leaf 229)))))))),
  (230, (.leaf 230)),
  (232, (.unit 180 246 (.unit 186 254 (.leaf 232)))),
  (234, (.leaf 234)),
  (241, (.unit 227 254 (.unit 240 258 (.unit 240 276 (.unit 240 409 (.leaf 241)))))),
  (245, (.unit 244 258 (.leaf 245))),
  (246, (.unit 227 254 (.leaf 246))),
  (248, (.unit 244 258 (.leaf 248))),
  (253, (.leaf 253)),
  (254, (.unit 186 350 (.unit 273 275 (.unit 227 278 (.leaf 254))))),
  (258, (.leaf 240)),
  (275, (.leaf 273)),
  (276, (.unit 240 409 (.unit 274 280 (.leaf 276)))),
  (278, (.unit 274 280 (.leaf 278))),
  (280, (.unit 274 350 (.unit 274 411 (.unit 408 409 (.leaf 280))))),
  (312, (.leaf 104)),
  (324, (.leaf 204)),
  (348, (.leaf 120)),
  (350, (.leaf 273)),
  (384, (.leaf 384)),
  (402, (.leaf 402)),
  (409, (.leaf 408)),
  (411, (.leaf 411)),
  (570, (.leaf 570)),
  (626, (.leaf 626)),
  (30, (.unit 22 61 (.unit 24 63 (.unit 24 79 (.unit 28 71 (.unit 28 83 (.leaf 30))))))),
  (31, (.unit 29 72 (.unit 29 81 (.leaf 31)))),
  (47, (.unit 22 61 (.leaf 47))),
  (61, (.leaf 22)),
  (63, (.unit 24 79 (.unit 43 67 (.unit 49 71 (.leaf 63))))),
  (67, (.unit 28 71 (.unit 28 83 (.unit 43 185 (.unit 43 247 (.unit 64 97 (.unit 64 233 (.leaf 67)))))))),
  (71, (.unit 28 83 (.unit 46 72 (.unit 46 189 (.unit 46 279 (.unit 49 173 (.unit 49 231 (.unit 49 250 (.leaf 71))))))))),
  (72, (.unit 29 81 (.unit 29 86 (.unit 60 83 (.unit 62 100 (.unit 62 249 (.leaf 72))))))),
  (79, (.leaf 24)),
  (81, (.unit 29 86 (.leaf 81))),
  (83, (.unit 60 190 (.unit 60 242 (.unit 60 288 (.leaf 83))))),
  (86, (.leaf 86)),
  (90, (.leaf 89)),
  (94, (.leaf 94)),
  (97, (.unit 64 233 (.leaf 97))),
  (99, (.leaf 99)),
  (100, (.unit 62 249 (.unit 96 109 (.unit 98 111 (.leaf 100))))),
  (106, (.leaf 106)),
  (109, (.unit 96 325 (.unit 96 352 (.unit 108 111 (.unit 108 114 (.unit 108 318 (.unit 108 332 (.leaf 109)))))))),
  (111, (.unit 98 302 (.unit 98 326 (.unit 98 410 (.unit 108 332 (.leaf 111)))))),
  (114, (.unit 108 332 (.leaf 114))),
  (122, (.unit 121 123 (.unit 121 349 (.unit 121 351 (.unit 167 200 (.leaf 122)))))),
  (123, (.unit 121 349 (.unit 121 351 (.unit 167 200 (.leaf 123))))),
  (127, (.leaf 127)),
  (165, (.leaf 159)),
  (168, (.unit 164 196 (.unit 167 200 (.leaf 168)))),
  (173, (.unit 163 185 (.unit 163 196 (.unit 163 233 (.unit 171 189 (.unit 171 199 (.unit 171 235 (.unit 167 200 (.leaf 173))))))))),
  (185, (.unit 163 196 (.unit 163 233 (.unit 181 247 (.unit 179 231 (.unit 179 259 (.leaf 185))))))),
  (189, (.unit 171 199 (.unit 171 235 (.unit 167 200 (.unit 187 255 (.unit 179 231 (.unit 179 259 (.leaf 189)))))))),
  (190, (.leaf 190)),
  (192, (.unit 164 196 (.unit 164 300 (.leaf 192)))),
  (194, (.leaf 159)),
  (196, (.leaf 164)),
  (199, (.unit 167 200 (.unit 167 349 (.unit 348 351 (.unit 171 235 (.leaf 199)))))),
  (200, (.leaf 167)),
  (206, (.leaf 206)),
  (208, (.unit 187 255 (.unit 207 328 (.unit 207 359 (.leaf 208))))),
  (210, (.unit 205 332 (.leaf 210))),
  (212, (.unit 198 315 (.unit 207 328 (.unit 207 359 (.leaf 212)))))] 0x1000000000004000000000002c001200000000000000000000400015c11dc041bfbff = some 0x400000000000004000000000000000000000000000000000000000b040001000000005000001001000000015f00047173057c0015f1dd7ffffdfff00000008f04b71f464ffdfffffffffcffffffff := by decide +kernel

theorem d7_run3 : d7.runSteps [
  (219, (.unit 89 286 (.unit 286 290 (.leaf 219)))),
  (224, (.unit 172 236 (.leaf 224))),
  (231, (.unit 179 259 (.leaf 231))),
  (233, (.unit 181 247 (.unit 187 255 (.leaf 233)))),
  (235, (.leaf 235)),
  (236, (.unit 172 302 (.leaf 236))),
  (242, (.leaf 242)),
  (247, (.unit 181 300 (.unit 246 260 (.leaf 247)))),
  (249, (.leaf 249)),
  (250, (.unit 246 260 (.leaf 250))),
  (255, (.unit 187 352 (.leaf 255))),
  (256, (.leaf 256)),
  (259, (.leaf 259)),
  (260, (.unit 246 328 (.unit 246 420 (.unit 402 404 (.leaf 260))))),
  (262, (.leaf 262)),
  (266, (.leaf 266)),
  (277, (.leaf 277)),
  (279, (.unit 278 282 (.leaf 279))),
  (281, (.leaf 281)),
  (282, (.unit 276 352 (.unit 276 403 (.unit 276 412 (.unit 402 404 (.unit 278 288 (.unit 278 359 (.unit 278 420 (.leaf 282))))))))),
  (286, (.leaf 286)),
  (288, (.leaf 288)),
  (300, (.leaf 300)),
  (302, (.unit 195 313 (.leaf 302))),
  (306, (.unit 198 315 (.leaf 306))),
  (313, (.leaf 313)),
  (315, (.unit 198 351 (.leaf 315))),
  (318, (.unit 108 332 (.leaf 318))),
  (325, (.unit 205 332 (.leaf 325))),
  (326, (.unit 205 332 (.leaf 326))),
  (328, (.unit 207 359 (.leaf 328))),
  (332, (.leaf 332)),
  (349, (.unit 121 351 (.unit 348 620 (.leaf 349)))),
  (351, (.leaf 348)),
  (352, (.unit 276 412 (.leaf 352))),
  (355, (.leaf 355)),
  (359, (.leaf 359)),
  (385, (.unit 384 390 (.unit 384 450 (.leaf 385)))),
  (387, (.unit 384 390 (.leaf 387))),
  (390, (.leaf 384)),
  (403, (.unit 276 412 (.unit 402 404 (.unit 402 420 (.leaf 403))))),
  (404, (.leaf 402)),
  (410, (.leaf 410)),
  (412, (.unit 411 416 (.unit 411 420 (.unit 411 435 (.unit 411 450 (.leaf 412)))))),
  (414, (.leaf 414)),
  (416, (.unit 411 420 (.unit 411 435 (.unit 411 450 (.leaf 416))))),
  (420, (.leaf 420)),
  (435, (.leaf 435)),
  (450, (.leaf 450)),
  (544, (.leaf 544)),
  (550, (.leaf 550)),
  (571, (.unit 570 572 (.leaf 571))),
  (572, (.leaf 570)),
  (607, (.leaf 607)),
  (610, (.leaf 610)),
  (620, (.leaf 620)),
  (627, (.leaf 626)),
  (629, (.leaf 626)),
  (32, (.unit 30 73 (.unit 30 84 (.unit 31 87 (.leaf 32))))),
  (73, (.unit 30 84 (.unit 30 91 (.leaf 47)))),
  (84, (.unit 30 91 (.unit 61 191 (.unit 61 243 (.unit 61 290 (.unit 243 265 (.leaf 84))))))),
  (85, (.unit 31 87 (.leaf 85))),
  (87, (.leaf 31)),
  (91, (.unit 90 129 (.unit 90 290 (.leaf 91)))),
  (95, (.unit 94 102 (.leaf 95))),
  (101, (.unit 63 251 (.unit 97 110 (.unit 99 112 (.leaf 101))))),
  (102, (.leaf 94)),
  (107, (.leaf 107)),
  (110, (.unit 97 329 (.unit 97 405 (.leaf 110)))),
  (112, (.unit 99 303 (.unit 99 330 (.unit 99 413 (.leaf 112))))),
  (115, (.unit 114 116 (.unit 114 340 (.leaf 115)))),
  (116, (.unit 114 340 (.unit 114 396 (.leaf 116)))),
  (124, (.unit 122 128 (.unit 122 353 (.unit 122 360 (.unit 123 356 (.leaf 124)))))),
  (126, (.leaf 126)),
  (128, (.unit 123 356 (.unit 123 432 (.unit 127 131 (.leaf 128))))),
  (129, (.unit 90 290 (.leaf 129))),
  (131, (.unit 127 366 (.unit 127 370 (.unit 127 430 (.leaf 131))))),
  (137, (.leaf 137)),
  (144, (.leaf 144)),
  (169, (.unit 165 197 (.unit 194 301 (.unit 168 201 (.leaf 169))))),
  (191, (.leaf 191)),
  (193, (.unit 165 197 (.unit 165 301 (.unit 192 304 (.leaf 193))))),
  (197, (.leaf 165)),
  (201, (.leaf 168)),
  (202, (.unit 168 354 (.unit 192 304 (.leaf 202)))),
  (209, (.leaf 209)),
  (211, (.unit 206 327 (.unit 206 340 (.unit 210 333 (.unit 210 334 (.leaf 211)))))),
  (213, (.unit 190 264 (.unit 199 316 (.unit 208 361 (.unit 210 333 (.unit 210 334 (.unit 212 336 (.leaf 213)))))))),
  (216, (.leaf 216)),
  (220, (.unit 219 376 (.unit 286 290 (.leaf 220)))),
  (225, (.unit 173 237 (.unit 224 308 (.leaf 225)))),
  (237, (.unit 173 303 (.leaf 237))),
  (238, (.unit 190 264 (.unit 224 308 (.leaf 238)))),
  (243, (.leaf 243)),
  (251, (.leaf 251)),
  (257, (.leaf 257)),
  (261, (.leaf 261)),
  (263, (.leaf 263)),
  (264, (.unit 190 366 (.leaf 264))),
  (267, (.leaf 267)),
  (268, (.unit 266 417 (.leaf 268))),
  (283, (.unit 277 353 (.unit 277 405 (.unit 277 418 (.leaf 283))))),
  (284, (.leaf 284)),
  (287, (.unit 286 290 (.leaf 287))),
  (289, (.leaf 289)),
  (290, (.leaf 286)),
  (292, (.leaf 292)),
  (298, (.unit 94 386 (.unit 192 304 (.unit 224 308 (.leaf 298))))),
  (301, (.leaf 194)),
  (303, (.leaf 303)),
  (304, (.leaf 192)),
  (307, (.unit 199 316 (.leaf 307))),
  (308, (.leaf 224)),
  (314, (.leaf 314)),
  (316, (.unit 199 353 (.leaf 316))),
  (319, (.unit 300 545 (.unit 300 608 (.leaf 319)))),
  (321, (.leaf 321)),
  (327, (.unit 206 340 (.leaf 327))),
  (329, (.unit 208 361 (.leaf 329))),
  (330, (.unit 208 361 (.leaf 330))),
  (333, (.unit 210 334 (.leaf 333))),
  (334, (.leaf 334)),
  (336, (.unit 212 360 (.unit 212 370 (.unit 306 552 (.unit 306 622 (.leaf 336)))))),
  (340, (.unit 114 396 (.unit 266 417 (.leaf 340)))),
  (353, (.unit 277 418 (.unit 349 356 (.leaf 353)))),
  (354, (.unit 349 356 (.leaf 354))),
  (356, (.unit 123 432 (.unit 349 573 (.unit 349 622 (.unit 571 712 (.leaf 356)))))),
  (357, (.leaf 357)),
  (360, (.leaf 360)),
  (361, (.leaf 361)),
  (366, (.leaf 366)),
  (370, (.leaf 370)),
  (376, (.leaf 219)),
  (386, (.leaf 386)),
  (388, (.unit 387 393 (.unit 387 453 (.leaf 388)))),
  (391, (.unit 385 451 (.unit 385 556 (.leaf 391)))),
  (393, (.leaf 387)),
  (396, (.unit 266 417 (.leaf 396))),
  (405, (.unit 277 418 (.unit 403 421 (.unit 403 608 (.leaf 405))))),
  (406, (.leaf 406)),
  (413, (.leaf 413)),
  (415, (.leaf 415)),
  (417, (.leaf 417)),
  (418, (.leaf 418)),
  (421, (.unit 403 608 (.unit 420 422 (.unit 420 439 (.leaf 421))))),
  (422, (.unit 420 439 (.unit 420 453 (.leaf 422)))),
  (426, (.leaf 426)),
  (430, (.leaf 430)),
  (432, (.leaf 432)),
  (436, (.leaf 436)),
  (437, (.leaf 437)),
  (439, (.unit 420 453 (.leaf 439))),
  (451, (.unit 385 556 (.unit 450 456 (.unit 450 486 (.unit 450 504 (.unit 504 506 (.leaf 451))))))),
  (453, (.leaf 453)),
  (456, (.unit 450 486 (.unit 450 504 (.unit 504 506 (.leaf 456))))),
  (486, (.leaf 486)),
  (504, (.leaf 504)),
  (536, (.leaf 536)),
  (538, (.leaf 538)),
  (545, (.unit 544 556 (.unit 544 650 (.leaf 545)))),
  (547, (.leaf 547)),
  (551, (.leaf 551)),
  (552, (.unit 550 656 (.leaf 552))),
  (556, (.unit 544 576 (.unit 544 650 (.unit 550 656 (.leaf 556))))),
  (573, (.leaf 571)),
  (574, (.leaf 574)),
  (576, (.unit 544 650 (.unit 572 717 (.leaf 576)))),
  (578, (.unit 572 717 (.leaf 578))),
  (596, (.unit 550 656 (.leaf 596))),
  (606, (.leaf 606)),
  (608, (.unit 607 612 (.unit 607 632 (.leaf 608)))),
  (611, (.leaf 611)),
  (612, (.unit 607 622 (.unit 607 632 (.unit 610 616 (.unit 610 634 (.unit 610 656 (.unit 616 660 (.leaf 612)))))))),
  (616, (.unit 610 656 (.leaf 616))),
  (621, (.leaf 621)),
  (622, (.unit 620 638 (.unit 620 712 (.unit 607 632 (.leaf 622))))),
  (628, (.leaf 628)),
  (630, (.leaf 630)),
  (632, (.leaf 632)),
  (634, (.unit 610 656 (.leaf 634))),
  (638, (.unit 620 712 (.leaf 638))),
  (650, (.leaf 650)),
  (656, (.leaf 656)),
  (672, (.leaf 672)),
  (698, (.leaf 698)),
  (712, (.leaf 571)),
  (713, (.unit 572 717 (.leaf 713))),
  (717, (.leaf 717)),
  (860, (.leaf 860)),
  (33, (.unit 32 88 (.leaf 33))),
  (88, (.leaf 32)),
  (92, (.leaf 92)),
  (103, (.leaf 95)),
  (113, (.unit 107 132 (.unit 107 317 (.unit 107 424 (.leaf 113))))),
  (117, (.unit 85 269 (.leaf 117))),
  (118, (.unit 102 310 (.unit 102 392 (.unit 102 452 (.leaf 118))))),
  (125, (.leaf 125)),
  (130, (.leaf 126)),
  (132, (.unit 107 317 (.unit 107 424 (.leaf 132)))),
  (133, (.unit 129 368 (.unit 129 378 (.unit 129 443 (.unit 243 265 (.leaf 133)))))),
  (138, (.leaf 137))] 0x400000000000004000000000000000000000000000000000000000b040001000000005000001001000000015f00047173057c0015f1dd7ffffdfff00000008f04b71f464ffdfffffffffcffffffff = some 0x10000000000000000000000000000000000023000400000100010400457c711dc01000057c0011cb05000000010000400000012c00b94477ff7c12df010443bff01177f2df1df417dfff1dffffff7fff193ff7fffffffffff001063fff7fffffdfffffffffffffffffffffff := by decide +kernel

theorem d7_run4 : d7.runSteps [
  (141, (.leaf 141)),
  (143, (.leaf 143)),
  (145, (.leaf 144)),
  (203, (.leaf 169)),
  (214, (.unit 191 265 (.unit 209 331 (.unit 209 363 (.leaf 214))))),
  (215, (.leaf 215)),
  (217, (.unit 202 322 (.unit 216 344 (.unit 216 371 (.leaf 217))))),
  (221, (.unit 220 378 (.leaf 221))),
  (239, (.unit 191 265 (.unit 225 309 (.leaf 239)))),
  (265, (.unit 191 368 (.leaf 243))),
  (269, (.unit 267 419 (.leaf 269))),
  (270, (.unit 238 338 (.leaf 270))),
  (285, (.unit 243 443 (.leaf 285))),
  (291, (.unit 287 368 (.unit 287 454 (.leaf 291)))),
  (293, (.leaf 293)),
  (294, (.unit 284 423 (.leaf 294))),
  (299, (.unit 95 389 (.unit 193 305 (.unit 225 309 (.unit 298 310 (.leaf 299)))))),
  (305, (.unit 197 320 (.leaf 193))),
  (309, (.leaf 225)),
  (310, (.unit 202 322 (.unit 238 338 (.leaf 298)))),
  (317, (.unit 107 424 (.leaf 317))),
  (320, (.unit 301 546 (.unit 301 609 (.leaf 320)))),
  (322, (.unit 202 367 (.leaf 322))),
  (331, (.unit 209 363 (.leaf 331))),
  (335, (.unit 211 341 (.unit 211 342 (.leaf 335)))),
  (337, (.unit 307 553 (.unit 307 623 (.leaf 337)))),
  (338, (.unit 238 428 (.leaf 338))),
  (341, (.unit 267 419 (.leaf 341))),
  (342, (.leaf 342)),
  (344, (.unit 216 371 (.leaf 344))),
  (358, (.unit 354 367 (.unit 354 577 (.unit 354 623 (.leaf 358))))),
  (362, (.leaf 362)),
  (363, (.unit 284 423 (.leaf 363))),
  (365, (.leaf 365)),
  (367, (.leaf 367)),
  (368, (.unit 287 454 (.leaf 368))),
  (371, (.leaf 371)),
  (372, (.leaf 372)),
  (377, (.unit 220 378 (.leaf 377))),
  (378, (.leaf 220)),
  (389, (.leaf 389)),
  (392, (.unit 386 452 (.unit 386 564 (.leaf 392)))),
  (394, (.unit 388 454 (.unit 388 557 (.leaf 394)))),
  (397, (.unit 267 419 (.leaf 397))),
  (399, (.leaf 399)),
  (407, (.leaf 407)),
  (419, (.leaf 419)),
  (423, (.unit 284 462 (.leaf 423))),
  (424, (.leaf 424)),
  (427, (.leaf 427)),
  (428, (.unit 426 446 (.leaf 428))),
  (431, (.leaf 431)),
  (433, (.leaf 433)),
  (438, (.leaf 438)),
  (440, (.leaf 440)),
  (441, (.leaf 441)),
  (443, (.leaf 443)),
  (444, (.leaf 444)),
  (446, (.unit 426 673 (.unit 426 714 (.leaf 446)))),
  (452, (.unit 386 564 (.leaf 452))),
  (454, (.unit 388 557 (.unit 453 459 (.unit 453 489 (.unit 453 510 (.unit 504 506 (.unit 510 511 (.leaf 454)))))))),
  (457, (.leaf 457)),
  (459, (.unit 453 489 (.unit 453 510 (.unit 504 506 (.unit 510 511 (.leaf 459)))))),
  (462, (.leaf 462)),
  (468, (.leaf 137)),
  (477, (.leaf 144)),
  (480, (.leaf 480)),
  (487, (.leaf 487)),
  (489, (.unit 376 675 (.leaf 489))),
  (492, (.leaf 492)),
  (505, (.unit 504 506 (.leaf 505))),
  (506, (.leaf 504)),
  (510, (.leaf 510)),
  (534, (.leaf 534)),
  (537, (.unit 536 558 (.leaf 537))),
  (539, (.unit 538 560 (.leaf 539))),
  (540, (.unit 536 558 (.unit 538 560 (.leaf 540)))),
  (546, (.leaf 546)),
  (548, (.unit 547 560 (.unit 547 653 (.leaf 548)))),
  (553, (.unit 551 657 (.leaf 553))),
  (554, (.leaf 554)),
  (557, (.unit 545 651 (.unit 551 657 (.leaf 557)))),
  (558, (.leaf 536)),
  (560, (.leaf 538)),
  (564, (.leaf 564)),
  (575, (.leaf 575)),
  (577, (.unit 573 718 (.leaf 577))),
  (579, (.unit 573 718 (.leaf 579))),
  (580, (.unit 574 715 (.unit 574 725 (.unit 576 719 (.unit 578 721 (.leaf 580)))))),
  (584, (.leaf 584)),
  (586, (.unit 547 653 (.unit 578 721 (.leaf 586)))),
  (597, (.unit 551 657 (.unit 596 600 (.unit 596 678 (.unit 596 739 (.leaf 597)))))),
  (600, (.unit 596 678 (.unit 596 739 (.leaf 600)))),
  (609, (.leaf 606)),
  (613, (.unit 611 617 (.unit 611 635 (.unit 611 664 (.unit 616 660 (.leaf 613)))))),
  (614, (.leaf 614)),
  (617, (.unit 611 664 (.unit 616 660 (.unit 616 800 (.leaf 617))))),
  (623, (.unit 621 639 (.unit 621 714 (.leaf 623)))),
  (624, (.leaf 624)),
  (631, (.leaf 631)),
  (633, (.leaf 633)),
  (635, (.unit 611 664 (.leaf 635))),
  (636, (.leaf 636)),
  (639, (.unit 621 714 (.leaf 639))),
  (640, (.leaf 640)),
  (644, (.leaf 644)),
  (646, (.leaf 646)),
  (651, (.leaf 651)),
  (653, (.leaf 653)),
  (657, (.leaf 657)),
  (658, (.leaf 658)),
  (660, (.leaf 616)),
  (664, (.leaf 664)),
  (673, (.unit 672 807 (.leaf 673))),
  (675, (.leaf 675)),
  (678, (.unit 596 739 (.unit 672 807 (.leaf 678)))),
  (699, (.leaf 699)),
  (700, (.unit 698 725 (.unit 698 779 (.unit 698 775 (.leaf 700))))),
  (714, (.unit 573 718 (.unit 713 719 (.unit 713 721 (.leaf 714))))),
  (715, (.unit 574 725 (.unit 713 719 (.unit 713 721 (.leaf 715))))),
  (718, (.unit 712 768 (.unit 712 806 (.leaf 718)))),
  (719, (.unit 576 731 (.unit 713 721 (.leaf 719)))),
  (721, (.unit 578 739 (.leaf 721))),
  (725, (.leaf 725)),
  (731, (.unit 672 807 (.leaf 731))),
  (739, (.leaf 739)),
  (759, (.leaf 759)),
  (762, (.leaf 762)),
  (768, (.leaf 768)),
  (775, (.leaf 775)),
  (779, (.leaf 779)),
  (785, (.leaf 785)),
  (800, (.leaf 800)),
  (806, (.leaf 806)),
  (807, (.leaf 807)),
  (861, (.leaf 860)),
  (93, (.leaf 33)),
  (119, (.unit 103 311 (.unit 103 395 (.unit 103 455 (.leaf 119))))),
  (134, (.unit 92 295 (.unit 125 364 (.unit 125 465 (.leaf 134))))),
  (135, (.leaf 135)),
  (139, (.leaf 139)),
  (142, (.leaf 142)),
  (146, (.unit 143 476 (.unit 143 481 (.leaf 146)))),
  (147, (.unit 141 474 (.unit 141 488 (.leaf 147)))),
  (149, (.unit 138 498 (.leaf 149))),
  (218, (.unit 203 323 (.unit 215 343 (.leaf 218)))),
  (222, (.unit 221 379 (.unit 221 380 (.leaf 222)))),
  (271, (.unit 239 339 (.leaf 271))),
  (295, (.unit 285 425 (.leaf 295))),
  (296, (.leaf 296)),
  (311, (.unit 203 323 (.unit 239 339 (.leaf 299)))),
  (323, (.unit 203 369 (.leaf 323))),
  (339, (.unit 214 364 (.unit 214 374 (.unit 239 429 (.leaf 339))))),
  (343, (.leaf 215)),
  (345, (.unit 217 373 (.leaf 345))),
  (346, (.unit 217 373 (.unit 270 448 (.unit 310 562 (.unit 310 648 (.leaf 346)))))),
  (364, (.unit 125 465 (.unit 285 425 (.leaf 364)))),
  (369, (.leaf 365)),
  (373, (.leaf 373)),
  (374, (.leaf 374)),
  (379, (.unit 221 380 (.unit 377 490 (.unit 377 676 (.leaf 379))))),
  (380, (.leaf 380)),
  (395, (.unit 389 455 (.unit 389 565 (.leaf 395)))),
  (398, (.leaf 398)),
  (400, (.unit 270 448 (.leaf 400))),
  (425, (.unit 285 463 (.leaf 425))),
  (429, (.unit 427 447 (.leaf 429))),
  (434, (.leaf 434)),
  (442, (.leaf 442)),
  (445, (.leaf 445)),
  (447, (.unit 427 676 (.unit 427 716 (.leaf 447)))),
  (448, (.leaf 448)),
  (455, (.unit 389 565 (.leaf 455))),
  (458, (.leaf 458)),
  (460, (.leaf 460)),
  (463, (.leaf 463)),
  (465, (.leaf 465)),
  (469, (.leaf 469)),
  (471, (.leaf 471)),
  (474, (.unit 141 488 (.leaf 474))),
  (476, (.unit 143 481 (.leaf 476))),
  (478, (.leaf 478)),
  (481, (.leaf 481)),
  (482, (.leaf 482)),
  (488, (.leaf 488)),
  (490, (.unit 377 676 (.leaf 490))),
  (493, (.leaf 493)),
  (495, (.leaf 495)),
  (498, (.unit 468 780 (.leaf 498))),
  (507, (.unit 505 511 (.unit 505 777 (.leaf 507)))),
  (508, (.leaf 508)),
  (511, (.unit 505 777 (.leaf 510))),
  (514, (.leaf 514)),
  (518, (.leaf 518)),
  (528, (.leaf 528)),
  (535, (.unit 534 542 (.unit 542 568 (.leaf 535)))),
  (541, (.unit 537 559 (.unit 539 561 (.leaf 541)))),
  (542, (.leaf 534)),
  (549, (.leaf 549)),
  (555, (.leaf 555)),
  (559, (.leaf 537)),
  (561, (.leaf 539)),
  (562, (.unit 540 566 (.unit 540 648 (.unit 548 654 (.unit 554 662 (.leaf 562)))))),
  (565, (.leaf 565)),
  (566, (.unit 540 648 (.unit 564 702 (.leaf 566)))),
  (581, (.unit 575 716 (.unit 575 726 (.unit 577 720 (.unit 579 722 (.leaf 581)))))),
  (582, (.leaf 582)),
  (585, (.unit 546 652 (.unit 584 733 (.leaf 585)))),
  (587, (.unit 579 722 (.leaf 587))),
  (588, (.unit 584 733 (.leaf 588))),
  (590, (.unit 586 741 (.leaf 590))),
  (598, (.unit 554 662 (.leaf 598))),
  (601, (.unit 600 745 (.leaf 601))),
  (603, (.leaf 603)),
  (615, (.unit 609 645 (.unit 609 652 (.leaf 615))))] 0x10000000000000000000000000000000000023000400000100010400457c711dc01000057c0011cb05000000010000400000012c00b94477ff7c12df010443bff01177f2df1df417dfff1dffffff7fff193ff7fffffffffff001063fff7fffffdfffffffffffffffffffffff = some 0x30000000000000c100020881048000080822ef001c00004b01172c51dffdf3ffcb705f7ffc77ffff7fc10044df04b7c774b2dffdfffffffffffdffff1f7ffffff7fffffffffffdffffffffffffffffff7ffffffffffffffff02feeffffffffffffffffffffffffffffffffff := by decide +kernel

theorem d7_run5 : d7.runSteps [
  (618, (.leaf 618)),
  (625, (.leaf 625)),
  (637, (.leaf 637)),
  (641, (.leaf 641)),
  (642, (.leaf 642)),
  (645, (.unit 609 652 (.leaf 645))),
  (647, (.leaf 647)),
  (648, (.unit 644 666 (.unit 646 668 (.leaf 648)))),
  (652, (.leaf 652)),
  (654, (.leaf 654)),
  (659, (.leaf 659)),
  (661, (.leaf 661)),
  (662, (.leaf 662)),
  (665, (.leaf 665)),
  (666, (.unit 644 732 (.unit 644 786 (.leaf 666)))),
  (668, (.unit 646 735 (.unit 646 790 (.leaf 668)))),
  (674, (.leaf 674)),
  (676, (.unit 675 811 (.leaf 676))),
  (679, (.leaf 679)),
  (681, (.unit 675 811 (.leaf 681))),
  (684, (.leaf 684)),
  (690, (.unit 564 702 (.unit 600 745 (.leaf 690)))),
  (701, (.unit 699 726 (.unit 699 794 (.unit 699 811 (.leaf 701))))),
  (702, (.leaf 702)),
  (704, (.leaf 704)),
  (706, (.leaf 706)),
  (716, (.unit 575 726 (.leaf 716))),
  (720, (.unit 577 732 (.leaf 720))),
  (722, (.unit 579 740 (.leaf 722))),
  (723, (.unit 715 761 (.unit 715 776 (.leaf 723)))),
  (726, (.leaf 726)),
  (727, (.leaf 727)),
  (732, (.leaf 732)),
  (733, (.leaf 584)),
  (735, (.unit 586 741 (.leaf 735))),
  (740, (.leaf 740)),
  (741, (.leaf 741)),
  (745, (.leaf 745)),
  (760, (.leaf 760)),
  (761, (.unit 759 764 (.leaf 761))),
  (763, (.unit 762 802 (.leaf 763))),
  (764, (.unit 759 777 (.unit 759 781 (.unit 762 802 (.leaf 764))))),
  (769, (.unit 768 825 (.unit 768 862 (.unit 861 864 (.unit 862 865 (.leaf 769)))))),
  (774, (.leaf 774)),
  (776, (.leaf 776)),
  (777, (.leaf 777)),
  (780, (.leaf 780)),
  (781, (.unit 779 794 (.unit 779 902 (.leaf 781)))),
  (786, (.unit 785 787 (.unit 785 825 (.leaf 786)))),
  (787, (.unit 785 825 (.leaf 787))),
  (790, (.leaf 790)),
  (794, (.unit 779 902 (.leaf 794))),
  (801, (.leaf 801)),
  (802, (.unit 762 809 (.unit 800 813 (.unit 800 919 (.leaf 802))))),
  (808, (.unit 806 825 (.unit 806 919 (.unit 806 967 (.leaf 808))))),
  (809, (.leaf 809)),
  (811, (.leaf 811)),
  (813, (.unit 800 919 (.leaf 813))),
  (825, (.unit 768 862 (.unit 861 864 (.unit 862 865 (.leaf 825))))),
  (826, (.leaf 826)),
  (828, (.leaf 828)),
  (846, (.leaf 846)),
  (862, (.unit 861 864 (.leaf 862))),
  (863, (.unit 861 864 (.leaf 863))),
  (864, (.leaf 861)),
  (902, (.leaf 902)),
  (919, (.leaf 919)),
  (922, (.leaf 922)),
  (967, (.leaf 967)),
  (136, (.unit 93 297 (.unit 296 466 (.unit 297 467 (.leaf 136))))),
  (140, (.leaf 140)),
  (148, (.unit 142 475 (.unit 142 491 (.leaf 148)))),
  (150, (.unit 135 464 (.unit 139 509 (.unit 149 499 (.unit 149 501 (.leaf 150)))))),
  (152, (.leaf 152)),
  (223, (.unit 222 381 (.leaf 223))),
  (297, (.unit 296 466 (.leaf 297))),
  (347, (.unit 218 375 (.unit 271 449 (.unit 311 563 (.unit 311 649 (.leaf 347)))))),
  (375, (.leaf 375)),
  (381, (.leaf 222)),
  (382, (.unit 296 466 (.leaf 382))),
  (401, (.unit 271 449 (.leaf 401))),
  (449, (.leaf 449)),
  (461, (.leaf 461)),
  (464, (.leaf 464)),
  (466, (.leaf 296)),
  (470, (.leaf 470)),
  (472, (.leaf 472)),
  (475, (.unit 142 491 (.leaf 475))),
  (479, (.unit 476 705 (.leaf 479))),
  (483, (.leaf 483)),
  (484, (.unit 474 736 (.leaf 484))),
  (491, (.leaf 491)),
  (494, (.leaf 494)),
  (496, (.leaf 496)),
  (499, (.unit 149 501 (.unit 469 782 (.leaf 499)))),
  (501, (.unit 471 795 (.leaf 501))),
  (509, (.leaf 509)),
  (512, (.leaf 512)),
  (515, (.leaf 515)),
  (516, (.leaf 516)),
  (519, (.unit 518 832 (.leaf 519))),
  (524, (.leaf 524)),
  (529, (.leaf 528)),
  (543, (.leaf 535)),
  (563, (.unit 541 567 (.unit 541 649 (.unit 549 589 (.unit 549 655 (.unit 585 734 (.unit 555 663 (.leaf 563)))))))),
  (567, (.unit 541 649 (.unit 565 703 (.leaf 567)))),
  (568, (.leaf 542)),
  (583, (.leaf 583)),
  (589, (.unit 549 655 (.unit 585 734 (.leaf 589)))),
  (591, (.unit 587 742 (.leaf 591))),
  (592, (.unit 582 729 (.unit 588 747 (.unit 590 749 (.leaf 592))))),
  (599, (.unit 555 663 (.leaf 599))),
  (602, (.leaf 602)),
  (604, (.unit 603 749 (.leaf 604))),
  (619, (.leaf 619)),
  (643, (.leaf 643)),
  (649, (.unit 645 667 (.unit 647 669 (.leaf 649)))),
  (655, (.leaf 655)),
  (663, (.leaf 663)),
  (667, (.unit 645 734 (.unit 645 789 (.unit 774 778 (.leaf 667))))),
  (669, (.unit 647 737 (.unit 647 792 (.leaf 669)))),
  (670, (.leaf 670)),
  (677, (.leaf 677)),
  (680, (.unit 674 814 (.leaf 680))),
  (682, (.leaf 682)),
  (685, (.unit 684 830 (.leaf 685))),
  (687, (.leaf 687)),
  (691, (.unit 565 703 (.leaf 691))),
  (692, (.unit 566 708 (.unit 603 749 (.leaf 692)))),
  (696, (.leaf 696)),
  (703, (.leaf 703)),
  (705, (.leaf 705)),
  (707, (.leaf 707)),
  (708, (.leaf 708)),
  (724, (.unit 716 770 (.unit 716 812 (.leaf 724)))),
  (728, (.leaf 728)),
  (729, (.unit 582 753 (.leaf 729))),
  (734, (.leaf 585)),
  (736, (.unit 587 742 (.unit 674 814 (.leaf 736)))),
  (737, (.unit 588 747 (.leaf 737))),
  (742, (.leaf 742)),
  (743, (.unit 590 749 (.leaf 743))),
  (746, (.leaf 746)),
  (747, (.leaf 747)),
  (749, (.leaf 749)),
  (753, (.unit 684 830 (.unit 690 908 (.leaf 753)))),
  (765, (.unit 760 770 (.unit 760 832 (.unit 760 838 (.leaf 765))))),
  (766, (.leaf 766)),
  (770, (.leaf 770)),
  (771, (.leaf 771)),
  (778, (.leaf 774)),
  (782, (.unit 780 795 (.unit 780 908 (.leaf 782)))),
  (783, (.leaf 783)),
  (788, (.unit 786 827 (.leaf 788))),
  (789, (.leaf 789)),
  (791, (.unit 786 827 (.unit 790 834 (.leaf 791)))),
  (792, (.leaf 792)),
  (795, (.unit 780 908 (.leaf 795))),
  (796, (.unit 790 834 (.leaf 796))),
  (803, (.unit 801 814 (.unit 801 924 (.leaf 803)))),
  (804, (.leaf 804)),
  (810, (.leaf 810)),
  (812, (.leaf 812)),
  (814, (.unit 801 924 (.leaf 814))),
  (815, (.leaf 815)),
  (819, (.leaf 819)),
  (821, (.leaf 821)),
  (827, (.leaf 827)),
  (829, (.leaf 829)),
  (830, (.leaf 830)),
  (832, (.leaf 832)),
  (834, (.leaf 834)),
  (838, (.leaf 838)),
  (847, (.leaf 847)),
  (848, (.unit 846 908 (.unit 846 898 (.leaf 848)))),
  (865, (.leaf 862)),
  (866, (.leaf 866)),
  (868, (.unit 863 869 (.leaf 868))),
  (869, (.unit 864 968 (.unit 864 974 (.unit 974 976 (.leaf 869))))),
  (871, (.leaf 871)),
  (878, (.leaf 878)),
  (882, (.leaf 882)),
  (894, (.leaf 894)),
  (898, (.leaf 898)),
  (903, (.unit 902 940 (.leaf 903))),
  (905, (.leaf 905)),
  (908, (.unit 902 940 (.leaf 908))),
  (918, (.leaf 918)),
  (920, (.leaf 920)),
  (923, (.unit 922 924 (.leaf 923))),
  (924, (.unit 922 928 (.unit 922 940 (.leaf 924)))),
  (928, (.leaf 928)),
  (933, (.leaf 933)),
  (939, (.leaf 939)),
  (940, (.leaf 940)),
  (966, (.leaf 966)),
  (968, (.unit 967 970 (.unit 967 975 (.leaf 968)))),
  (970, (.unit 967 975 (.leaf 970))),
  (974, (.leaf 974)),
  (975, (.leaf 975)),
  (151, (.unit 136 467 (.unit 140 473 (.unit 140 513 (.leaf 151))))),
  (153, (.unit 152 522 (.leaf 153))),
  (383, (.leaf 223)),
  (467, (.leaf 297)),
  (473, (.unit 140 513 (.leaf 473))),
  (485, (.unit 475 738 (.leaf 485))),
  (497, (.leaf 497)),
  (500, (.unit 470 784 (.leaf 500))),
  (502, (.unit 382 688 (.unit 472 797 (.leaf 502)))),
  (513, (.leaf 513)),
  (517, (.leaf 517)),
  (520, (.leaf 520)),
  (522, (.leaf 152)),
  (525, (.unit 524 852 (.leaf 525))),
  (530, (.unit 529 880 (.unit 878 884 (.unit 880 886 (.leaf 530))))),
  (569, (.leaf 543)),
  (593, (.unit 583 730 (.unit 589 748 (.unit 591 750 (.leaf 593))))),
  (594, (.leaf 594)),
  (605, (.unit 599 683 (.unit 599 744 (.leaf 605)))),
  (671, (.leaf 619)),
  (683, (.unit 599 744 (.unit 677 816 (.leaf 683)))),
  (686, (.leaf 686)),
  (688, (.unit 687 840 (.leaf 688))),
  (693, (.unit 567 709 (.unit 602 748 (.leaf 693)))),
  (694, (.unit 568 710 (.leaf 694))),
  (697, (.leaf 697)),
  (709, (.leaf 709)),
  (710, (.unit 696 900 (.leaf 710))),
  (730, (.unit 583 754 (.leaf 730))),
  (738, (.unit 589 748 (.unit 677 816 (.leaf 738)))),
  (744, (.unit 591 750 (.leaf 744))),
  (748, (.leaf 748)),
  (750, (.leaf 750)),
  (751, (.unit 592 755 (.leaf 751))),
  (754, (.unit 691 909 (.leaf 754)))] 0x30000000000000c100020881048000080822ef001c00004b01172c51dffdf3ffcb705f7ffc77ffff7fc10044df04b7c774b2dffdfffffffffffdffff1f7ffffff7fffffffffffdffffffffffffffffff7ffffffffffffffff02feeffffffffffffffffffffffffffffffffff = some 0xc5c0000018211dc012c4400440b7f001c0457e28ffdf1dfeffcf7f86ffffffffff7fff7dfffffffffffffffffffffff7ffffffffffffffc735ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffff := by decide +kernel

theorem d7_run6 : d7.runSteps [
  (755, (.unit 687 840 (.unit 692 910 (.leaf 755)))),
  (767, (.unit 766 823 (.leaf 767))),
  (772, (.unit 771 835 (.leaf 772))),
  (784, (.leaf 784)),
  (793, (.unit 789 833 (.unit 792 836 (.leaf 793)))),
  (797, (.leaf 797)),
  (798, (.unit 792 836 (.leaf 798))),
  (805, (.leaf 805)),
  (816, (.leaf 816)),
  (817, (.leaf 817)),
  (820, (.leaf 820)),
  (822, (.leaf 822)),
  (823, (.unit 766 850 (.leaf 823))),
  (831, (.leaf 831)),
  (833, (.leaf 833)),
  (835, (.unit 771 872 (.leaf 835))),
  (836, (.leaf 836)),
  (839, (.leaf 839)),
  (840, (.leaf 840)),
  (849, (.unit 847 953 (.unit 847 971 (.leaf 849)))),
  (850, (.leaf 850)),
  (852, (.leaf 852)),
  (854, (.leaf 854)),
  (867, (.leaf 867)),
  (870, (.leaf 868)),
  (872, (.leaf 872)),
  (873, (.unit 866 899 (.unit 866 909 (.leaf 873)))),
  (877, (.leaf 877)),
  (879, (.unit 878 884 (.leaf 879))),
  (880, (.unit 878 884 (.leaf 880))),
  (883, (.leaf 883)),
  (884, (.leaf 878)),
  (895, (.unit 894 914 (.leaf 895))),
  (899, (.leaf 899)),
  (900, (.leaf 900)),
  (904, (.leaf 904)),
  (906, (.unit 905 946 (.leaf 906))),
  (909, (.leaf 909)),
  (910, (.unit 898 935 (.unit 905 946 (.leaf 910)))),
  (914, (.leaf 894)),
  (921, (.leaf 918)),
  (925, (.leaf 925)),
  (926, (.leaf 926)),
  (929, (.unit 928 944 (.unit 928 998 (.leaf 929)))),
  (932, (.leaf 932)),
  (934, (.leaf 934)),
  (935, (.leaf 935)),
  (941, (.unit 939 953 (.unit 939 983 (.leaf 941)))),
  (942, (.leaf 942)),
  (944, (.unit 928 998 (.leaf 944))),
  (946, (.leaf 946)),
  (953, (.leaf 953)),
  (956, (.leaf 956)),
  (969, (.leaf 966)),
  (971, (.unit 968 976 (.unit 970 980 (.leaf 971)))),
  (972, (.unit 968 976 (.leaf 972))),
  (976, (.leaf 974)),
  (977, (.unit 970 980 (.leaf 977))),
  (980, (.leaf 980)),
  (983, (.leaf 983)),
  (991, (.leaf 991)),
  (998, (.leaf 998)),
  (154, (.unit 153 526 (.leaf 154))),
  (503, (.unit 383 689 (.unit 473 799 (.leaf 503)))),
  (521, (.leaf 521)),
  (523, (.unit 153 526 (.leaf 523))),
  (526, (.unit 522 855 (.leaf 526))),
  (531, (.unit 530 886 (.leaf 531))),
  (595, (.unit 594 757 (.leaf 595))),
  (689, (.leaf 689)),
  (695, (.unit 569 711 (.unit 605 752 (.leaf 695)))),
  (711, (.unit 697 901 (.leaf 711))),
  (752, (.unit 593 756 (.leaf 752))),
  (756, (.unit 686 837 (.unit 693 911 (.leaf 756)))),
  (757, (.leaf 594)),
  (773, (.leaf 773)),
  (799, (.leaf 799)),
  (818, (.leaf 818)),
  (824, (.leaf 824)),
  (837, (.leaf 837)),
  (841, (.leaf 841)),
  (842, (.leaf 842)),
  (844, (.leaf 844)),
  (851, (.leaf 851)),
  (853, (.leaf 853)),
  (855, (.leaf 855)),
  (856, (.leaf 856)),
  (874, (.unit 867 973 (.unit 867 984 (.leaf 874)))),
  (875, (.leaf 875)),
  (881, (.leaf 877)),
  (885, (.unit 879 992 (.unit 883 993 (.leaf 885)))),
  (886, (.leaf 880)),
  (888, (.leaf 888)),
  (896, (.unit 895 915 (.leaf 896))),
  (901, (.leaf 901)),
  (907, (.leaf 907)),
  (911, (.unit 899 936 (.unit 904 945 (.leaf 911)))),
  (912, (.unit 900 937 (.leaf 912))),
  (915, (.leaf 895)),
  (927, (.leaf 927)),
  (930, (.leaf 930)),
  (936, (.unit 932 945 (.unit 932 952 (.leaf 936)))),
  (937, (.leaf 937)),
  (943, (.leaf 943)),
  (945, (.leaf 945)),
  (947, (.leaf 947)),
  (948, (.leaf 948)),
  (952, (.leaf 952)),
  (954, (.leaf 954)),
  (957, (.unit 956 958 (.leaf 957))),
  (958, (.unit 956 962 (.leaf 958))),
  (962, (.leaf 962)),
  (973, (.unit 969 979 (.unit 972 981 (.leaf 973)))),
  (978, (.unit 972 981 (.leaf 978))),
  (979, (.leaf 979)),
  (981, (.unit 971 993 (.leaf 981))),
  (984, (.leaf 984)),
  (985, (.leaf 985)),
  (988, (.leaf 988)),
  (990, (.leaf 990)),
  (992, (.unit 991 1003 (.leaf 992))),
  (993, (.unit 991 1003 (.leaf 993))),
  (999, (.unit 998 1001 (.unit 998 1003 (.leaf 999)))),
  (1001, (.leaf 1001)),
  (1003, (.leaf 1003)),
  (1016, (.leaf 1016)),
  (1028, (.leaf 1028)),
  (155, (.leaf 155)),
  (527, (.unit 154 532 (.unit 523 857 (.leaf 527)))),
  (532, (.leaf 532)),
  (758, (.leaf 595)),
  (843, (.unit 773 876 (.leaf 843))),
  (845, (.leaf 845)),
  (857, (.leaf 857)),
  (858, (.unit 844 960 (.leaf 858))),
  (876, (.leaf 876)),
  (887, (.unit 881 995 (.leaf 887))),
  (889, (.leaf 889)),
  (890, (.leaf 890)),
  (897, (.unit 896 916 (.leaf 897))),
  (913, (.unit 901 938 (.unit 907 949 (.leaf 913)))),
  (916, (.leaf 896)),
  (931, (.leaf 931)),
  (938, (.leaf 938)),
  (949, (.leaf 949)),
  (950, (.leaf 950)),
  (955, (.unit 952 959 (.leaf 955))),
  (959, (.leaf 959)),
  (960, (.leaf 960)),
  (963, (.leaf 963)),
  (982, (.unit 973 994 (.leaf 982))),
  (986, (.leaf 986)),
  (989, (.unit 988 996 (.leaf 989))),
  (994, (.unit 990 1002 (.leaf 994))),
  (995, (.leaf 995)),
  (996, (.leaf 988)),
  (1000, (.leaf 1000)),
  (1002, (.leaf 1002)),
  (1004, (.leaf 1004)),
  (1006, (.leaf 1006)),
  (1007, (.leaf 1007)),
  (1011, (.leaf 1011)),
  (1015, (.leaf 1015)),
  (1017, (.unit 1016 1022 (.leaf 1017))),
  (1022, (.leaf 1022)),
  (1025, (.leaf 1025)),
  (1027, (.leaf 1027)),
  (1029, (.leaf 1028)),
  (533, (.leaf 155)),
  (859, (.unit 845 961 (.leaf 859))),
  (891, (.leaf 891)),
  (892, (.leaf 892)),
  (917, (.leaf 897)),
  (951, (.unit 931 1005 (.leaf 951))),
  (961, (.leaf 961)),
  (964, (.leaf 964)),
  (987, (.leaf 987)),
  (997, (.leaf 989)),
  (1005, (.unit 1000 1031 (.leaf 1005))),
  (1008, (.unit 1006 1012 (.leaf 1008))),
  (1009, (.leaf 1009)),
  (1012, (.unit 1011 1018 (.leaf 1012))),
  (1018, (.leaf 1015)),
  (1019, (.leaf 1019)),
  (1023, (.unit 1022 1033 (.leaf 1023))),
  (1026, (.unit 1025 1031 (.leaf 1026))),
  (1030, (.leaf 1027)),
  (1031, (.leaf 1031)),
  (1033, (.leaf 1033)),
  (893, (.leaf 893)),
  (965, (.leaf 965)),
  (1010, (.leaf 1010)),
  (1013, (.leaf 1013)),
  (1020, (.leaf 1020)),
  (1024, (.leaf 1024)),
  (1032, (.leaf 1032)),
  (1034, (.leaf 1034)),
  (1036, (.leaf 1036)),
  (1037, (.leaf 1037)),
  (1014, (.leaf 1014)),
  (1021, (.leaf 1021)),
  (1035, (.leaf 1035)),
  (1038, (.leaf 1038)),
  (1040, (.leaf 1040)),
  (1039, (.leaf 1039)),
  (1041, (.leaf 1041)),
  (1042, (.leaf 1042)),
  (1043, (.leaf 1043))] 0xc5c0000018211dc012c4400440b7f001c0457e28ffdf1dfeffcf7f86ffffffffff7fff7dfffffffffffffffffffffff7ffffffffffffffc735ffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffff = some 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel

theorem d7_core : d7.Core := by
  refine d7.core_of_final (Ffin := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (fun v hs h0 => ?_) (by decide +kernel)
  have g0 := d7.runSteps_sound _ _ _ d7_run0 v hs h0
  have g1 := d7.runSteps_sound _ _ _ d7_run1 v hs g0
  have g2 := d7.runSteps_sound _ _ _ d7_run2 v hs g1
  have g3 := d7.runSteps_sound _ _ _ d7_run3 v hs g2
  have g4 := d7.runSteps_sound _ _ _ d7_run4 v hs g3
  have g5 := d7.runSteps_sound _ _ _ d7_run5 v hs g4
  have g6 := d7.runSteps_sound _ _ _ d7_run6 v hs g5
  exact g6

theorem d7_valid : d7.Valid where
  hn := by decide
  hcode := by unfold CodeInj; decide +kernel
  hC := by decide
  hrep0 := by decide +kernel
  hnodup := by decide +kernel
  hiso := d7_iso
  hcore := d7_core

/-- **Turán's conjecture for n = 7.** Every nontrivial graph property on 7 vertices
(not necessarily monotone) has sensitivity at least 6. -/
-- CLAIM: partial
theorem turan_seven (f : SimpleGraph (Fin 7) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : 6 ≤ sensitivity f := by
  obtain ⟨G, hG⟩ := Data.main d7_valid f hf hnt
  exact hG.trans (le_sensitivity f G)

/-- **Turán's conjecture for all n ≤ 7.** Every nontrivial graph property on `n ≤ 7` vertices
(not necessarily monotone) has sensitivity at least `n - 1`. -/
-- CLAIM: partial
theorem turan_le_seven (n : ℕ) (hn : n ≤ 7) (f : SimpleGraph (Fin n) → Bool)
    (hf : IsGraphProperty f) (hnt : ∃ G H, f G ≠ f H) : n - 1 ≤ sensitivity f := by
  interval_cases n
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact turan_two f hf hnt
  · exact turan_three f hf hnt
  · exact turan_four f hf hnt
  · exact turan_five f hf hnt
  · exact turan_six f hf hnt
  · exact turan_seven f hf hnt

end TuranSensitivity
