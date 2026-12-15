import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Degree vs sensitivity (Tao's optimization constant 37): small weighted compositions are ruled out

`C₃₇` is the best exponent in `s(f) ≤ deg(f)^C`; the record lower bound is `log₃ 6 ≈ 1.631`
(Kushilevitz), the upper limit is `2` (Huang).  Every known record function is a *weighted
composition*: an outer Boolean function `F` on `k` variables, variable `i` carrying a weight `wᵢ`,
all of whose monomials have weighted degree `≤ D`, with `F(0) = 0` and `F(eᵢ) = 1` for every `i`.
Substituting a fully sensitive degree-`wᵢ` block for variable `i` gives a function of degree `≤ D`
whose sensitivity is the total number of block inputs.  The largest known blocks have
`1, 3, 6, 9, 13, 18` inputs for weights `1, 2, 3, 4, 5, 6` (the first four are optimal).

The smallest targets that would beat the record are degree 5 with sensitivity 14
(`log 14 / log 5 ≈ 1.640`), degree 6 with sensitivity 19 (`log 19 / log 6 ≈ 1.643`) and degree 7
with sensitivity 24 (`log 24 / log 7 ≈ 1.633`).

This file proves that **no outer function exists** for
* every weight list reaching 19 inputs at degree 6 with at most 13 outer variables (23 lists,
  `no_outer_function_deg6_sens19`), among them the list `2,2,2,2,1,1,1,1,1,1,1` that earlier
  computer searches left undecided;
* every weight list reaching 14 inputs at degree 5 with at most 11 outer variables (9 lists,
  `no_outer_function_deg5_sens14`);
* every weight list reaching 24 inputs at degree 7 with at most 12 outer variables (39 lists,
  `no_outer_function_deg7_sens24`).

Each proof is a linear-programming certificate: an integer function `phi` of the *type* of an input
(how many variables of each weight class are set) whose sum over the supersets of every monomial of
weighted degree `≤ D` vanishes, while `F(0) = 0`, `F(eᵢ) = 1`, `0 ≤ F ≤ 1` force
`∑ₓ phi(x) F(x) > 0`.

The one list with 13 variables, `2,2,2,1^10`, is different: its linear program is feasible, and the
proof (`infeasible_d6_w2x3_1x10`) uses that the number of inputs of a given type on which `F` is 1
is an *integer*.  It is a chain of certificates, each giving one new integer bound on such a count
by rounding, until the bounds contradict each other.

## Encoding

Inputs and monomials are subsets of the `k` outer variables, written as bit masks `< 2^k`: bit `i`
of a mask says whether variable `i` is in the set, and variable `i` has weight `w[i]`.
`S &&& x = S` says `S ⊆ x`.  A real multilinear polynomial `∑_S a(S) ∏_{i∈S} xᵢ` takes the value
`∑_{S ⊆ x} a(S)` at the 0/1 point with support `x`.

## What is not claimed

These are statements about one construction scheme, not about `C₃₇` itself: they do not show that
degree 6 with sensitivity 19 (or degree 5 with 14, or degree 7 with 24) is impossible.  The lists of
weight lists were enumerated by a script, not inside Lean.  The weight lists not covered are
`2,2,1^13`, `2,1^16`, `3,1^13`, `1^19` at degree 6, `2,1^11`, `1^14` at degree 5, and
thirteen lists with 13 or more variables at degree 7.  For five of those thirteen (`3,2,2,2,1^9`,
`2^5,1^9`, `3,3,1^12`, `4,2,1^12` and `4,1^15`) an LP solver reports the same kind of certificate (not
checked in this file); for all the others the linear program is feasible.
-/

namespace DegreeVsSensitivityExponent

/-! ## Definitions -/

/-- `dot l x = ∑ᵢ (bit i of x) · l[i]`: the total of the entries of `l` selected by the mask `x`. -/
def dot : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: l, x => x % 2 * p + dot l (x / 2)

/-- Weighted degree of the monomial with variable set `S`, for the weight list `w`. -/
def wdeg (w : List ℕ) (S : ℕ) : ℕ := dot w S

/-- `F` is the 0/1 function on `k` variables computed by the real multilinear polynomial with
coefficients `a`: `F(x) = ∑_{S ⊆ x} a(S)` for every input `x`. -/
def IsPolynomial (k : ℕ) (F : ℕ → Bool) (a : ℕ → ℝ) : Prop :=
  ∀ x < 2 ^ k, (if F x then (1 : ℝ) else 0) =
    ∑ S ∈ (Finset.range (2 ^ k)).filter (fun S => S &&& x = S), a S

/-- An outer function for the weight list `w` and degree bound `D`: a 0/1 function on `w.length`
variables that is `0` at the origin, `1` at every unit vector, and is computed by a real
multilinear polynomial all of whose monomials have weighted degree at most `D`. -/
def Feasible (w : List ℕ) (D : ℕ) : Prop :=
  ∃ (F : ℕ → Bool) (a : ℕ → ℝ), IsPolynomial w.length F a ∧
    (∀ S < 2 ^ w.length, D < wdeg w S → a S = 0) ∧
    F 0 = false ∧ ∀ i < w.length, F (2 ^ i) = true

/-! ## Sanity tests of the definitions -/

-- all four weight-2 variables: weighted degree 8
example : wdeg [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] 15 = 8 := by decide
-- two weight-2 variables and three weight-1 variables: weighted degree 7
example : wdeg [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (1 + 2 + 16 + 32 + 64) = 7 := by decide
-- all seven weight-1 variables: 7; all 11 variables: 15
example : wdeg [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (2047 - 15) = 7 ∧
    wdeg [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] 2047 = 15 := by decide
-- the subset test: {0, 4} ⊆ {0, 1, 4} but {0, 4} ⊄ {0, 1}
example : (1 + 16) &&& (1 + 2 + 16) = 1 + 16 ∧ (1 + 16) &&& (1 + 2) ≠ 1 + 16 := by decide
-- unit vectors are the masks `2 ^ i`
example : wdeg [3, 2, 1] (2 ^ 0) = 3 ∧ wdeg [3, 2, 1] (2 ^ 1) = 2 ∧ wdeg [3, 2, 1] (2 ^ 2) = 1 := by
  decide

-- the definition is satisfiable where it should be: not-all-equal on three weight-1 variables
-- (`x₁ + x₂ + x₃ - x₁x₂ - x₁x₃ - x₂x₃`) is an outer function at degree bound 2
example : Feasible [1, 1, 1] 2 := by
  refine ⟨fun x => decide (x ≠ 0 ∧ x ≠ 7),
    fun S => if S = 1 ∨ S = 2 ∨ S = 4 then 1 else if S = 3 ∨ S = 5 ∨ S = 6 then -1 else 0,
    ?_, ?_, by decide, ?_⟩
  · intro x hx
    have hx' : x < 8 := by simpa using hx
    interval_cases x <;> simp [Finset.sum_filter, Finset.sum_range_succ]
  · intro S hS hw
    have hS' : S < 8 := by simpa using hS
    interval_cases S <;> simp [wdeg, dot] at hw ⊢
  · intro i hi
    have hi' : i < 3 := by simpa using hi
    interval_cases i <;> decide

/-! ## Kernel-friendly sums and the superset sum -/

/-- `∑_{x < 2^k} f (lo + x)`, by halving (shallow recursion, cheap for the kernel). -/
def sumBin (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, lo => f lo
  | k + 1, lo => sumBin f k lo + sumBin f k (lo + 2 ^ k)

/-- `∀ x < 2^k, p (lo + x)`, by halving. -/
def allBin (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | k + 1, lo => allBin p k lo && allBin p k (lo + 2 ^ k)

theorem sumBin_eq (f : ℕ → ℤ) (k lo : ℕ) :
    sumBin f k lo = ∑ x ∈ Finset.range (2 ^ k), f (lo + x) := by
  induction k generalizing lo with
  | zero => simp [sumBin]
  | succ k ih =>
    rw [sumBin, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [add_assoc]

theorem sumBin_range (f : ℕ → ℤ) (k : ℕ) : sumBin f k 0 = ∑ x ∈ Finset.range (2 ^ k), f x := by
  simpa using sumBin_eq f k 0

theorem allBin_spec (p : ℕ → Bool) (k lo : ℕ) (h : allBin p k lo = true) :
    ∀ x < 2 ^ k, p (lo + x) = true := by
  induction k generalizing lo with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simpa [allBin] using h
  | succ k ih =>
    simp only [allBin, Bool.and_eq_true] at h
    intro x hx
    rw [pow_succ, mul_two] at hx
    by_cases hlt : x < 2 ^ k
    · exact ih lo h.1 x hlt
    · have h2 := ih (lo + 2 ^ k) h.2 (x - 2 ^ k) (by omega)
      have e : lo + 2 ^ k + (x - 2 ^ k) = lo + x := by omega
      rwa [e] at h2

/-- A check done in `N` slices of `2^m` consecutive values covers everything below `2^m * N`. -/
theorem all_of_slices (p : ℕ → Bool) (m N : ℕ)
    (h : ∀ j < N, allBin p m (2 ^ m * j) = true) : ∀ S < 2 ^ m * N, p S = true := by
  intro S hS
  have hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  have hj : S / 2 ^ m < N := Nat.div_lt_of_lt_mul hS
  have h2 := allBin_spec p m (2 ^ m * (S / 2 ^ m)) (h _ hj) (S % 2 ^ m) (Nat.mod_lt _ hpos)
  rwa [Nat.div_add_mod] at h2

theorem sum_range_two_mul (g : ℕ → ℤ) (n : ℕ) :
    ∑ x ∈ Finset.range (2 * n), g x = ∑ y ∈ Finset.range n, (g (2 * y) + g (2 * y + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem land_eq_iff (S x : ℕ) :
    S &&& x = S ↔ ∀ i, S.testBit i = true → x.testBit i = true := by
  constructor
  · intro h i hi
    have h2 : (S &&& x).testBit i = S.testBit i := by rw [h]
    rw [Nat.testBit_and, hi] at h2
    simpa using h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hs : S.testBit i with
    | false => simp
    | true => simp [h i hs]

/-- Subset test, one bit at a time. -/
theorem sub_double (S y b : ℕ) (hb : b < 2) :
    S &&& (2 * y + b) = S ↔ S % 2 ≤ b ∧ S / 2 &&& y = S / 2 := by
  rw [land_eq_iff, land_eq_iff]
  have h2 : (2 * y + b) / 2 = y := by omega
  have hm : (2 * y + b) % 2 = b := by omega
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · by_contra hc
      have hS : S % 2 = 1 := by omega
      have hb0 : b = 0 := by omega
      have h3 := h 0 (by rw [Nat.testBit_zero]; simpa using hS)
      rw [Nat.testBit_zero, hm, hb0] at h3
      simp at h3
    · have h3 := h (i + 1) (by rw [Nat.testBit_succ]; exact hi)
      rwa [Nat.testBit_succ, h2] at h3
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero =>
      rw [Nat.testBit_zero] at hi ⊢
      rw [hm]
      have hS : S % 2 = 1 := by simpa using hi
      have hb1 : b = 1 := by omega
      simp [hb1]
    | succ i =>
      rw [Nat.testBit_succ] at hi ⊢
      rw [h2]
      exact h i hi

/-- `∑_{x ⊇ S} t (acc + dot l x)` over the masks `x < 2^l.length`, visiting only the supersets. -/
def supSum (t : ℕ → ℤ) : List ℕ → ℕ → ℕ → ℤ
  | [], S, acc => if S = 0 then t acc else 0
  | p :: l, S, acc =>
    if S % 2 = 1 then supSum t l (S / 2) (acc + p)
    else supSum t l (S / 2) acc + supSum t l (S / 2) (acc + p)

theorem supSum_eq (t : ℕ → ℤ) : ∀ (l : List ℕ) (S acc : ℕ),
    supSum t l S acc =
      ∑ x ∈ Finset.range (2 ^ l.length), if S &&& x = S then t (acc + dot l x) else 0
  | [], S, acc => by
    simp only [supSum, List.length_nil, pow_zero, Finset.range_one, Finset.sum_singleton, dot,
      Nat.and_zero, add_zero]
    by_cases h : S = 0
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  | p :: l, S, acc => by
    rw [List.length_cons, pow_succ', sum_range_two_mul]
    have d0 : ∀ y, dot (p :: l) (2 * y) = dot l y := by
      intro y
      simp only [dot]
      rw [show 2 * y % 2 = 0 by omega, show 2 * y / 2 = y by omega, zero_mul, zero_add]
    have d1 : ∀ y, dot (p :: l) (2 * y + 1) = p + dot l y := by
      intro y
      simp only [dot]
      rw [show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega, one_mul]
    have e1 : ∀ y, (S &&& (2 * y + 1) = S) ↔ (S / 2 &&& y = S / 2) := by
      intro y
      rw [sub_double S y 1 (by norm_num)]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    by_cases hS : S % 2 = 1
    · have e0 : ∀ y, ¬ (S &&& (2 * y) = S) := by
        intro y h
        have h2 := (sub_double S y 0 (by norm_num)).mp (by simpa using h)
        omega
      rw [supSum, if_pos hS, supSum_eq t l (S / 2) (acc + p)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [if_neg (e0 y), zero_add, d1]
      simp only [e1, add_assoc]
    · have e0 : ∀ y, (S &&& (2 * y) = S) ↔ (S / 2 &&& y = S / 2) := by
        intro y
        have h2 := sub_double S y 0 (by norm_num)
        rw [add_zero] at h2
        rw [h2]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [supSum, if_neg hS, supSum_eq t l (S / 2) acc, supSum_eq t l (S / 2) (acc + p),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [d0, d1]
      simp only [e0, e1, add_assoc]

/-! ## The certificate criterion -/

/-- The check for one monomial `S`: if its weighted degree is `≤ D`, the certificate
`x ↦ t (dot pv x)` sums to zero over the inputs containing `S`. -/
def lightOK (w : List ℕ) (D : ℕ) (t : ℕ → ℤ) (pv : List ℕ) (S : ℕ) : Bool :=
  decide (wdeg w S ≤ D → supSum t pv S 0 = 0)

/-- The least possible contribution of the input `x` to `∑ phi(x) F(x)`, given `F(0) = 0`,
`F(eᵢ) = 1` and `F(x) ∈ {0, 1}`. -/
def low (k : ℕ) (phi : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x = 0 then 0 else if ∃ i < k, x = 2 ^ i then phi x else min (phi x) 0

/-- A certificate that passes the check gives the identity `∑ₓ phi(x) F(x) = 0` for every 0/1
function `F` computed by a polynomial with all monomials of weighted degree `≤ D`. -/
theorem cert_zero (w pv : List ℕ) (t : ℕ → ℤ) (D : ℕ) (hlen : pv.length = w.length)
    (hpsi : ∀ S < 2 ^ w.length, lightOK w D t pv S = true) (F : ℕ → Bool) (a : ℕ → ℝ)
    (hrep : IsPolynomial w.length F a) (hdeg : ∀ S < 2 ^ w.length, D < wdeg w S → a S = 0) :
    ∑ x ∈ Finset.range (2 ^ w.length), t (dot pv x) * (if F x then (1 : ℤ) else 0) = 0 := by
  -- superset sums of the certificate vanish on light monomials
  have hpsi' : ∀ S < 2 ^ w.length, wdeg w S ≤ D →
      (∑ x ∈ Finset.range (2 ^ w.length), if S &&& x = S then t (dot pv x) else 0) = 0 := by
    intro S hS hw
    have h := hpsi S hS
    unfold lightOK at h
    have h2 := of_decide_eq_true h hw
    rw [supSum_eq, hlen] at h2
    simpa using h2
  -- hence `∑ phi(x) F(x) = 0`
  have hE : ∑ x ∈ Finset.range (2 ^ w.length),
      ((t (dot pv x) : ℤ) : ℝ) * (if F x then (1 : ℝ) else 0) = 0 := by
    have hx : ∀ x ∈ Finset.range (2 ^ w.length),
        ((t (dot pv x) : ℤ) : ℝ) * (if F x then (1 : ℝ) else 0)
        = ∑ S ∈ Finset.range (2 ^ w.length),
            if S &&& x = S then ((t (dot pv x) : ℤ) : ℝ) * a S else 0 := by
      intro x hx
      rw [hrep x (Finset.mem_range.mp hx), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hx, Finset.sum_comm]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hS' := Finset.mem_range.mp hS
    by_cases hw : D < wdeg w S
    · simp [hdeg S hS' hw]
    · have hz := hpsi' S hS' (by omega)
      have hz' : (∑ x ∈ Finset.range (2 ^ w.length),
          if S &&& x = S then ((t (dot pv x) : ℤ) : ℝ) else 0) = 0 := by
        have hc : ((∑ x ∈ Finset.range (2 ^ w.length),
            if S &&& x = S then t (dot pv x) else 0 : ℤ) : ℝ) = 0 := by
          rw [hz]; simp
        refine Eq.trans ?_ hc
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      calc ∑ x ∈ Finset.range (2 ^ w.length),
            (if S &&& x = S then ((t (dot pv x) : ℤ) : ℝ) * a S else 0)
          = (∑ x ∈ Finset.range (2 ^ w.length),
              if S &&& x = S then ((t (dot pv x) : ℤ) : ℝ) else 0) * a S := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> simp
        _ = 0 := by rw [hz', zero_mul]
  have hcast : ((∑ x ∈ Finset.range (2 ^ w.length),
      t (dot pv x) * (if F x then (1 : ℤ) else 0) : ℤ) : ℝ) = 0 := by
    refine Eq.trans ?_ hE
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  exact Int.cast_eq_zero.mp hcast

/-- **Certificate criterion.**  If `phi x = t (dot pv x)` sums to zero over the supersets of every
monomial of weighted degree `≤ D`, and the forced lower bound on `∑ₓ phi(x) F(x)` is positive,
then the weight list `w` has no outer function at degree bound `D`. -/
theorem no_outer (w pv : List ℕ) (t : ℕ → ℤ) (D : ℕ) (hlen : pv.length = w.length)
    (hpsi : ∀ S < 2 ^ w.length, lightOK w D t pv S = true)
    (hgap : 0 < sumBin (low w.length (fun x => t (dot pv x))) w.length 0) : ¬ Feasible w D := by
  rintro ⟨F, a, hrep, hdeg, h0, h1⟩
  have hzero := cert_zero w pv t D hlen hpsi F a hrep hdeg
  -- but the values of `F` at the origin and the unit vectors force it to be positive
  have hlow : ∀ x ∈ Finset.range (2 ^ w.length),
      low w.length (fun x => t (dot pv x)) x ≤ t (dot pv x) * (if F x then (1 : ℤ) else 0) := by
    intro x _
    unfold low
    by_cases hx0 : x = 0
    · subst hx0
      simp [h0]
    · rw [if_neg hx0]
      by_cases hu : ∃ i < w.length, x = 2 ^ i
      · rw [if_pos hu]
        obtain ⟨i, hi, rfl⟩ := hu
        rw [h1 i hi]
        simp
      · rw [if_neg hu]
        cases hF : F x
        · simp
        · simp
  have hsum : 0 < ∑ x ∈ Finset.range (2 ^ w.length),
      t (dot pv x) * (if F x then (1 : ℤ) else 0) := by
    calc 0 < sumBin (low w.length (fun x => t (dot pv x))) w.length 0 := hgap
      _ = ∑ x ∈ Finset.range (2 ^ w.length), low w.length (fun x => t (dot pv x)) x :=
          sumBin_range _ _
      _ ≤ _ := Finset.sum_le_sum hlow
  rw [hzero] at hsum
  exact absurd hsum (lt_irrefl 0)

/-! ## Counting by type, and chains of certificates

When the linear program is feasible we argue with integers.  Fix place values `pv`; the *type* of
an input `x` is `dot pv x`, and `cnt k pv F τ` is the number of inputs of type `τ` on which `F` is 1.
Every certificate gives a linear identity `∑_τ t τ * cnt τ = 0`.  Starting from the obvious bounds
`0 ≤ cnt τ ≤ (number of inputs of type τ)`, each step uses one identity to prove a new bound
`v ≤ cnt i` (or `cnt i ≤ v`): if it failed, then `cnt i ≤ v - 1` because `cnt i` is an integer, and
over the box of current bounds the identity's left side would be positive. -/

/-- Number of inputs of type `τ` on which `F` is 1. -/
def cnt (k : ℕ) (pv : List ℕ) (F : ℕ → Bool) (τ : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (2 ^ k), if dot pv x = τ then (if F x then (1 : ℤ) else 0) else 0

theorem sum_by_type (k n : ℕ) (pv : List ℕ) (F : ℕ → Bool) (t : ℕ → ℤ)
    (ht : ∀ a, n ≤ a → t a = 0) :
    ∑ x ∈ Finset.range (2 ^ k), t (dot pv x) * (if F x then (1 : ℤ) else 0)
      = ∑ τ ∈ Finset.range n, t τ * cnt k pv F τ := by
  unfold cnt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : dot pv x < n
  · rw [Finset.sum_eq_single (dot pv x)]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr h) hnot
  · rw [ht _ (by omega), zero_mul]
    symm
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have hne : dot pv x ≠ τ := by
      have := Finset.mem_range.mp hτ
      omega
    rw [if_neg hne, mul_zero]

/-- The identity given by a certificate, in terms of the counts by type. -/
theorem type_identity (w pv : List ℕ) (t : ℕ → ℤ) (D n : ℕ) (hlen : pv.length = w.length)
    (hpsi : ∀ S < 2 ^ w.length, lightOK w D t pv S = true) (ht : ∀ a, n ≤ a → t a = 0)
    (F : ℕ → Bool) (a : ℕ → ℝ) (hrep : IsPolynomial w.length F a)
    (hdeg : ∀ S < 2 ^ w.length, D < wdeg w S → a S = 0) :
    ∑ τ ∈ Finset.range n, t τ * cnt w.length pv F τ = 0 := by
  rw [← sum_by_type w.length n pv F t ht]
  exact cert_zero w pv t D hlen hpsi F a hrep hdeg

/-- The number of inputs of type `τ`, computed by `supSum`. -/
theorem tot_eq (pv : List ℕ) (τ : ℕ) :
    supSum (fun a => if a = τ then (1 : ℤ) else 0) pv 0 0
      = ∑ x ∈ Finset.range (2 ^ pv.length), if dot pv x = τ then (1 : ℤ) else 0 := by
  rw [supSum_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem cnt_nonneg (k : ℕ) (pv : List ℕ) (F : ℕ → Bool) (τ : ℕ) : 0 ≤ cnt k pv F τ := by
  unfold cnt
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> norm_num

theorem cnt_le_tot (pv : List ℕ) (F : ℕ → Bool) (τ : ℕ) :
    cnt pv.length pv F τ ≤ supSum (fun a => if a = τ then (1 : ℤ) else 0) pv 0 0 := by
  rw [tot_eq]
  unfold cnt
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> norm_num

theorem cnt_eq_tot (pv : List ℕ) (F : ℕ → Bool) (τ : ℕ)
    (hall : ∀ x < 2 ^ pv.length, dot pv x = τ → F x = true) :
    cnt pv.length pv F τ = supSum (fun a => if a = τ then (1 : ℤ) else 0) pv 0 0 := by
  rw [tot_eq]
  unfold cnt
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : dot pv x = τ
  · rw [if_pos h, if_pos h, hall x (Finset.mem_range.mp hx) h]
    simp
  · rw [if_neg h, if_neg h]

theorem cnt_eq_zero (k : ℕ) (pv : List ℕ) (F : ℕ → Bool) (τ : ℕ)
    (hnone : ∀ x < 2 ^ k, dot pv x = τ → F x = false) : cnt k pv F τ = 0 := by
  unfold cnt
  refine Finset.sum_eq_zero fun x hx => ?_
  by_cases h : dot pv x = τ
  · rw [if_pos h, hnone x (Finset.mem_range.mp hx) h]
    simp
  · rw [if_neg h]

theorem all_of_one (p : ℕ → Bool) (k : ℕ) (h : allBin p k 0 = true) : ∀ x < 2 ^ k, p x = true := by
  intro x hx
  have h2 := allBin_spec p k 0 h x hx
  rwa [zero_add] at h2

/-- `f` with the value at `i` replaced by `v`. -/
def upd (f : ℕ → ℤ) (i : ℕ) (v : ℤ) : ℕ → ℤ := fun τ => if τ = i then v else f τ

/-- The counts `c` lie in the box `lo ≤ c ≤ hi` (types below `n`). -/
def InBox (c lo hi : ℕ → ℤ) (n : ℕ) : Prop := ∀ τ < n, lo τ ≤ c τ ∧ c τ ≤ hi τ

/-- `∑_{τ < n} f τ`, by plain recursion. -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

/-- The least value of `∑ t τ * c τ` over the box. -/
def boxMin (t lo hi : ℕ → ℤ) (n : ℕ) : ℤ :=
  sumTo (fun τ => if 0 ≤ t τ then t τ * lo τ else t τ * hi τ) n

theorem box_false {c lo hi t : ℕ → ℤ} {n : ℕ} (hin : InBox c lo hi n)
    (hid : ∑ τ ∈ Finset.range n, t τ * c τ = 0) (hpos : 0 < boxMin t lo hi n) : False := by
  unfold boxMin at hpos
  rw [sumTo_eq] at hpos
  have hle : ∑ τ ∈ Finset.range n, (if 0 ≤ t τ then t τ * lo τ else t τ * hi τ)
      ≤ ∑ τ ∈ Finset.range n, t τ * c τ := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨h1, h2⟩ := hin τ (Finset.mem_range.mp hτ)
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left h1 h
    · exact mul_le_mul_of_nonpos_left h2 (le_of_lt (not_le.mp h))
  rw [hid] at hle
  exact absurd hpos (not_lt.mpr hle)

theorem box_set_lo {c lo hi : ℕ → ℤ} {n : ℕ} (hin : InBox c lo hi n) (i : ℕ) (v : ℤ)
    (h : v ≤ c i) : InBox c (upd lo i v) hi n := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := hin τ hτ
  refine ⟨?_, h2⟩
  show (if τ = i then v else lo τ) ≤ c τ
  split_ifs with e
  · rw [e]; exact h
  · exact h1

theorem box_set_hi {c lo hi : ℕ → ℤ} {n : ℕ} (hin : InBox c lo hi n) (i : ℕ) (v : ℤ)
    (h : c i ≤ v) : InBox c lo (upd hi i v) n := by
  intro τ hτ
  obtain ⟨h1, h2⟩ := hin τ hτ
  refine ⟨h1, ?_⟩
  show c τ ≤ (if τ = i then v else hi τ)
  split_ifs with e
  · rw [e]; exact h
  · exact h2

/-- One step: a new lower bound `v ≤ c i`, by one identity and rounding. -/
theorem box_lo {c lo hi t : ℕ → ℤ} {n : ℕ} (hin : InBox c lo hi n)
    (hid : ∑ τ ∈ Finset.range n, t τ * c τ = 0) (i : ℕ) (v : ℤ)
    (hpos : 0 < boxMin t lo (upd hi i (v - 1)) n) : InBox c (upd lo i v) hi n := by
  refine box_set_lo hin i v ?_
  by_contra hc
  exact box_false (box_set_hi hin i (v - 1) (by omega)) hid hpos

/-- One step: a new upper bound `c i ≤ v`, by one identity and rounding. -/
theorem box_hi {c lo hi t : ℕ → ℤ} {n : ℕ} (hin : InBox c lo hi n)
    (hid : ∑ τ ∈ Finset.range n, t τ * c τ = 0) (i : ℕ) (v : ℤ)
    (hpos : 0 < boxMin t (upd lo i (v + 1)) hi n) : InBox c lo (upd hi i v) n := by
  refine box_set_hi hin i v ?_
  by_contra hc
  exact box_false (box_set_lo hin i (v + 1) (by omega)) hid hpos

/-! ## The certificates

Each block below gives, for one weight list `w`: the place values `pv` (variable `i` of weight class
`c` gets `16^c`, so `dot pv x` encodes how many variables of each class are set), the certificate
table `t`, the kernel checks (in slices of at most 256 monomials, run one after another to keep
memory flat) and the resulting theorem. -/

set_option Elab.async false

/-! ### Weights [5, 3], degree bound 6 (forced lower bound 10) -/

def w_c0 : List ℕ := [5, 3]
def pv_c0 : List ℕ := [1, 16]
def t_c0 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 10
  | 1, 0 => 10
  | 1, 1 => -10
  | _, _ => 0
theorem c0_s0 : allBin (lightOK w_c0 6 t_c0 pv_c0) 2 (2 ^ 2 * 0) = true := by decide +kernel
theorem c0_slices : ∀ j < 1, allBin (lightOK w_c0 6 t_c0 pv_c0) 2 (2 ^ 2 * j) = true
  | 0, _ => c0_s0
  | j + 1, h => absurd h (by omega)
theorem c0_gap : 0 < sumBin (low w_c0.length (fun x => t_c0 (dot pv_c0 x))) w_c0.length 0 := by
  decide +kernel
theorem infeasible_d6_w5_3 : ¬ Feasible [5, 3] 6 :=
  no_outer w_c0 pv_c0 t_c0 6 rfl
    (fun S hS => all_of_slices _ 2 1 c0_slices S (lt_of_lt_of_eq hS (by decide))) c0_gap

/-! ### Weights [5, 2, 2], degree bound 6 (forced lower bound 10) -/

def w_c1 : List ℕ := [5, 2, 2]
def pv_c1 : List ℕ := [1, 16, 16]
def t_c1 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 5
  | 1, 0 => 10
  | 1, 1 => -5
  | _, _ => 0
theorem c1_s0 : allBin (lightOK w_c1 6 t_c1 pv_c1) 3 (2 ^ 3 * 0) = true := by decide +kernel
theorem c1_slices : ∀ j < 1, allBin (lightOK w_c1 6 t_c1 pv_c1) 3 (2 ^ 3 * j) = true
  | 0, _ => c1_s0
  | j + 1, h => absurd h (by omega)
theorem c1_gap : 0 < sumBin (low w_c1.length (fun x => t_c1 (dot pv_c1 x))) w_c1.length 0 := by
  decide +kernel
theorem infeasible_d6_w5_2x2 : ¬ Feasible [5, 2, 2] 6 :=
  no_outer w_c1 pv_c1 t_c1 6 rfl
    (fun S hS => all_of_slices _ 3 1 c1_slices S (lt_of_lt_of_eq hS (by decide))) c1_gap

/-! ### Weights [4, 4, 1], degree bound 6 (forced lower bound 10) -/

def w_c2 : List ℕ := [4, 4, 1]
def pv_c2 : List ℕ := [1, 1, 16]
def t_c2 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 1, 0 => 10
  | 2, 0 => -10
  | _, _ => 0
theorem c2_s0 : allBin (lightOK w_c2 6 t_c2 pv_c2) 3 (2 ^ 3 * 0) = true := by decide +kernel
theorem c2_slices : ∀ j < 1, allBin (lightOK w_c2 6 t_c2 pv_c2) 3 (2 ^ 3 * j) = true
  | 0, _ => c2_s0
  | j + 1, h => absurd h (by omega)
theorem c2_gap : 0 < sumBin (low w_c2.length (fun x => t_c2 (dot pv_c2 x))) w_c2.length 0 := by
  decide +kernel
theorem infeasible_d6_w4x2_1 : ¬ Feasible [4, 4, 1] 6 :=
  no_outer w_c2 pv_c2 t_c2 6 rfl
    (fun S hS => all_of_slices _ 3 1 c2_slices S (lt_of_lt_of_eq hS (by decide))) c2_gap

/-! ### Weights [3, 3, 3, 1], degree bound 6 (forced lower bound 6) -/

def w_c3 : List ℕ := [3, 3, 3, 1]
def pv_c3 : List ℕ := [1, 1, 1, 16]
def t_c3 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -9
  | 0, 1 => 6
  | 1, 0 => 6
  | 1, 1 => -3
  | 2, 0 => -3
  | 3, 1 => 3
  | _, _ => 0
theorem c3_s0 : allBin (lightOK w_c3 6 t_c3 pv_c3) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c3_slices : ∀ j < 1, allBin (lightOK w_c3 6 t_c3 pv_c3) 4 (2 ^ 4 * j) = true
  | 0, _ => c3_s0
  | j + 1, h => absurd h (by omega)
theorem c3_gap : 0 < sumBin (low w_c3.length (fun x => t_c3 (dot pv_c3 x))) w_c3.length 0 := by
  decide +kernel
theorem infeasible_d6_w3x3_1 : ¬ Feasible [3, 3, 3, 1] 6 :=
  no_outer w_c3 pv_c3 t_c3 6 rfl
    (fun S hS => all_of_slices _ 4 1 c3_slices S (lt_of_lt_of_eq hS (by decide))) c3_gap

/-! ### Weights [4, 3, 2, 1], degree bound 6 (forced lower bound 10) -/

def w_c4 : List ℕ := [4, 3, 2, 1]
def pv_c4 : List ℕ := [1, 16, 256, 4096]
def t_c4 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16, acc / 4096 % 16 with
  | 0, 0, 0, 0 => -10
  | 0, 1, 0, 0 => 10
  | 1, 0, 0, 0 => 10
  | 1, 1, 0, 0 => -10
  | _, _, _, _ => 0
theorem c4_s0 : allBin (lightOK w_c4 6 t_c4 pv_c4) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c4_slices : ∀ j < 1, allBin (lightOK w_c4 6 t_c4 pv_c4) 4 (2 ^ 4 * j) = true
  | 0, _ => c4_s0
  | j + 1, h => absurd h (by omega)
theorem c4_gap : 0 < sumBin (low w_c4.length (fun x => t_c4 (dot pv_c4 x))) w_c4.length 0 := by
  decide +kernel
theorem infeasible_d6_w4_3_2_1 : ¬ Feasible [4, 3, 2, 1] 6 :=
  no_outer w_c4 pv_c4 t_c4 6 rfl
    (fun S hS => all_of_slices _ 4 1 c4_slices S (lt_of_lt_of_eq hS (by decide))) c4_gap

/-! ### Weights [3, 3, 2, 2, 1], degree bound 6 (forced lower bound 6) -/

def w_c5 : List ℕ := [3, 3, 2, 2, 1]
def pv_c5 : List ℕ := [1, 1, 16, 16, 256]
def t_c5 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 7
  | 0, 2, 0 => -4
  | 1, 0, 0 => 6
  | 1, 1, 0 => -3
  | 2, 0, 0 => -2
  | 2, 1, 0 => -1
  | 2, 2, 0 => 4
  | _, _, _ => 0
theorem c5_s0 : allBin (lightOK w_c5 6 t_c5 pv_c5) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c5_slices : ∀ j < 1, allBin (lightOK w_c5 6 t_c5 pv_c5) 5 (2 ^ 5 * j) = true
  | 0, _ => c5_s0
  | j + 1, h => absurd h (by omega)
theorem c5_gap : 0 < sumBin (low w_c5.length (fun x => t_c5 (dot pv_c5 x))) w_c5.length 0 := by
  decide +kernel
theorem infeasible_d6_w3x2_2x2_1 : ¬ Feasible [3, 3, 2, 2, 1] 6 :=
  no_outer w_c5 pv_c5 t_c5 6 rfl
    (fun S hS => all_of_slices _ 5 1 c5_slices S (lt_of_lt_of_eq hS (by decide))) c5_gap

/-! ### Weights [4, 2, 2, 2, 1], degree bound 6 (forced lower bound 6) -/

def w_c6 : List ℕ := [4, 2, 2, 2, 1]
def pv_c6 : List ℕ := [1, 16, 16, 16, 256]
def t_c6 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -9
  | 0, 0, 1 => 3
  | 0, 1, 0 => 3
  | 0, 3, 1 => -3
  | 1, 0, 0 => 9
  | 1, 0, 1 => -3
  | 1, 1, 0 => -3
  | 1, 3, 1 => 3
  | _, _, _ => 0
theorem c6_s0 : allBin (lightOK w_c6 6 t_c6 pv_c6) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c6_slices : ∀ j < 1, allBin (lightOK w_c6 6 t_c6 pv_c6) 5 (2 ^ 5 * j) = true
  | 0, _ => c6_s0
  | j + 1, h => absurd h (by omega)
theorem c6_gap : 0 < sumBin (low w_c6.length (fun x => t_c6 (dot pv_c6 x))) w_c6.length 0 := by
  decide +kernel
theorem infeasible_d6_w4_2x3_1 : ¬ Feasible [4, 2, 2, 2, 1] 6 :=
  no_outer w_c6 pv_c6 t_c6 6 rfl
    (fun S hS => all_of_slices _ 5 1 c6_slices S (lt_of_lt_of_eq hS (by decide))) c6_gap

/-! ### Weights [3, 2, 2, 2, 2, 1], degree bound 6 (forced lower bound 6) -/

def w_c7 : List ℕ := [3, 2, 2, 2, 2, 1]
def pv_c7 : List ℕ := [1, 16, 16, 16, 16, 256]
def t_c7 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -9
  | 0, 1, 0 => 3
  | 0, 4, 0 => -3
  | 1, 0, 0 => 9
  | 1, 1, 0 => -3
  | 1, 4, 0 => 3
  | _, _, _ => 0
theorem c7_s0 : allBin (lightOK w_c7 6 t_c7 pv_c7) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c7_slices : ∀ j < 1, allBin (lightOK w_c7 6 t_c7 pv_c7) 6 (2 ^ 6 * j) = true
  | 0, _ => c7_s0
  | j + 1, h => absurd h (by omega)
theorem c7_gap : 0 < sumBin (low w_c7.length (fun x => t_c7 (dot pv_c7 x))) w_c7.length 0 := by
  decide +kernel
theorem infeasible_d6_w3_2x4_1 : ¬ Feasible [3, 2, 2, 2, 2, 1] 6 :=
  no_outer w_c7 pv_c7 t_c7 6 rfl
    (fun S hS => all_of_slices _ 6 1 c7_slices S (lt_of_lt_of_eq hS (by decide))) c7_gap

/-! ### Weights [2, 2, 2, 2, 2, 2, 1], degree bound 6 (forced lower bound 3) -/

def w_c8 : List ℕ := [2, 2, 2, 2, 2, 2, 1]
def pv_c8 : List ℕ := [1, 1, 1, 1, 1, 1, 16]
def t_c8 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 4
  | 1, 0 => 4
  | 1, 1 => -1
  | 2, 0 => -1
  | 5, 1 => 1
  | 6, 0 => 1
  | 6, 1 => -4
  | _, _ => 0
theorem c8_s0 : allBin (lightOK w_c8 6 t_c8 pv_c8) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c8_slices : ∀ j < 1, allBin (lightOK w_c8 6 t_c8 pv_c8) 7 (2 ^ 7 * j) = true
  | 0, _ => c8_s0
  | j + 1, h => absurd h (by omega)
theorem c8_gap : 0 < sumBin (low w_c8.length (fun x => t_c8 (dot pv_c8 x))) w_c8.length 0 := by
  decide +kernel
theorem infeasible_d6_w2x6_1 : ¬ Feasible [2, 2, 2, 2, 2, 2, 1] 6 :=
  no_outer w_c8 pv_c8 t_c8 6 rfl
    (fun S hS => all_of_slices _ 7 1 c8_slices S (lt_of_lt_of_eq hS (by decide))) c8_gap

/-! ### Weights [5, 2, 1, 1, 1], degree bound 6 (forced lower bound 10) -/

def w_c9 : List ℕ := [5, 2, 1, 1, 1]
def pv_c9 : List ℕ := [1, 16, 256, 256, 256]
def t_c9 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 10
  | 1, 0, 0 => 10
  | 1, 1, 0 => -10
  | _, _, _ => 0
theorem c9_s0 : allBin (lightOK w_c9 6 t_c9 pv_c9) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c9_slices : ∀ j < 1, allBin (lightOK w_c9 6 t_c9 pv_c9) 5 (2 ^ 5 * j) = true
  | 0, _ => c9_s0
  | j + 1, h => absurd h (by omega)
theorem c9_gap : 0 < sumBin (low w_c9.length (fun x => t_c9 (dot pv_c9 x))) w_c9.length 0 := by
  decide +kernel
theorem infeasible_d6_w5_2_1x3 : ¬ Feasible [5, 2, 1, 1, 1] 6 :=
  no_outer w_c9 pv_c9 t_c9 6 rfl
    (fun S hS => all_of_slices _ 5 1 c9_slices S (lt_of_lt_of_eq hS (by decide))) c9_gap

/-! ### Weights [4, 3, 1, 1, 1, 1], degree bound 6 (forced lower bound 10) -/

def w_c10 : List ℕ := [4, 3, 1, 1, 1, 1]
def pv_c10 : List ℕ := [1, 16, 256, 256, 256, 256]
def t_c10 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 10
  | 1, 0, 0 => 10
  | 1, 1, 0 => -10
  | _, _, _ => 0
theorem c10_s0 : allBin (lightOK w_c10 6 t_c10 pv_c10) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c10_slices : ∀ j < 1, allBin (lightOK w_c10 6 t_c10 pv_c10) 6 (2 ^ 6 * j) = true
  | 0, _ => c10_s0
  | j + 1, h => absurd h (by omega)
theorem c10_gap : 0 < sumBin (low w_c10.length (fun x => t_c10 (dot pv_c10 x))) w_c10.length 0 := by
  decide +kernel
theorem infeasible_d6_w4_3_1x4 : ¬ Feasible [4, 3, 1, 1, 1, 1] 6 :=
  no_outer w_c10 pv_c10 t_c10 6 rfl
    (fun S hS => all_of_slices _ 6 1 c10_slices S (lt_of_lt_of_eq hS (by decide))) c10_gap

/-! ### Weights [3, 3, 2, 1, 1, 1, 1], degree bound 6 (forced lower bound 4) -/

def w_c11 : List ℕ := [3, 3, 2, 1, 1, 1, 1]
def pv_c11 : List ℕ := [1, 1, 16, 256, 256, 256, 256]
def t_c11 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 0, 1 => 2
  | 0, 0, 4 => -1
  | 0, 1, 0 => 6
  | 0, 1, 1 => -1
  | 0, 1, 4 => 1
  | 1, 0, 0 => 7
  | 1, 0, 1 => -1
  | 1, 1, 0 => -3
  | 2, 0, 0 => -4
  | 2, 0, 4 => 1
  | 2, 1, 1 => 1
  | 2, 1, 4 => -1
  | _, _, _ => 0
theorem c11_s0 : allBin (lightOK w_c11 6 t_c11 pv_c11) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c11_slices : ∀ j < 1, allBin (lightOK w_c11 6 t_c11 pv_c11) 7 (2 ^ 7 * j) = true
  | 0, _ => c11_s0
  | j + 1, h => absurd h (by omega)
theorem c11_gap : 0 < sumBin (low w_c11.length (fun x => t_c11 (dot pv_c11 x))) w_c11.length 0 := by
  decide +kernel
theorem infeasible_d6_w3x2_2_1x4 : ¬ Feasible [3, 3, 2, 1, 1, 1, 1] 6 :=
  no_outer w_c11 pv_c11 t_c11 6 rfl
    (fun S hS => all_of_slices _ 7 1 c11_slices S (lt_of_lt_of_eq hS (by decide))) c11_gap

/-! ### Weights [4, 2, 2, 1, 1, 1, 1], degree bound 6 (forced lower bound 4) -/

def w_c12 : List ℕ := [4, 2, 2, 1, 1, 1, 1]
def pv_c12 : List ℕ := [1, 16, 16, 256, 256, 256, 256]
def t_c12 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -8
  | 0, 0, 1 => 1
  | 0, 1, 0 => 4
  | 0, 2, 1 => -1
  | 1, 0, 0 => 8
  | 1, 0, 1 => -1
  | 1, 1, 0 => -4
  | 1, 2, 1 => 1
  | _, _, _ => 0
theorem c12_s0 : allBin (lightOK w_c12 6 t_c12 pv_c12) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c12_slices : ∀ j < 1, allBin (lightOK w_c12 6 t_c12 pv_c12) 7 (2 ^ 7 * j) = true
  | 0, _ => c12_s0
  | j + 1, h => absurd h (by omega)
theorem c12_gap : 0 < sumBin (low w_c12.length (fun x => t_c12 (dot pv_c12 x))) w_c12.length 0 := by
  decide +kernel
theorem infeasible_d6_w4_2x2_1x4 : ¬ Feasible [4, 2, 2, 1, 1, 1, 1] 6 :=
  no_outer w_c12 pv_c12 t_c12 6 rfl
    (fun S hS => all_of_slices _ 7 1 c12_slices S (lt_of_lt_of_eq hS (by decide))) c12_gap

/-! ### Weights [3, 2, 2, 2, 1, 1, 1, 1], degree bound 6 (forced lower bound 5) -/

def w_c13 : List ℕ := [3, 2, 2, 2, 1, 1, 1, 1]
def pv_c13 : List ℕ := [1, 16, 16, 16, 256, 256, 256, 256]
def t_c13 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 5
  | 0, 3, 0 => -5
  | 1, 0, 0 => 10
  | 1, 1, 0 => -5
  | 1, 3, 0 => 5
  | _, _, _ => 0
theorem c13_s0 : allBin (lightOK w_c13 6 t_c13 pv_c13) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c13_slices : ∀ j < 1, allBin (lightOK w_c13 6 t_c13 pv_c13) 8 (2 ^ 8 * j) = true
  | 0, _ => c13_s0
  | j + 1, h => absurd h (by omega)
theorem c13_gap : 0 < sumBin (low w_c13.length (fun x => t_c13 (dot pv_c13 x))) w_c13.length 0 := by
  decide +kernel
theorem infeasible_d6_w3_2x3_1x4 : ¬ Feasible [3, 2, 2, 2, 1, 1, 1, 1] 6 :=
  no_outer w_c13 pv_c13 t_c13 6 rfl
    (fun S hS => all_of_slices _ 8 1 c13_slices S (lt_of_lt_of_eq hS (by decide))) c13_gap

/-! ### Weights [2, 2, 2, 2, 2, 1, 1, 1, 1], degree bound 6 (forced lower bound 10) -/

def w_c14 : List ℕ := [2, 2, 2, 2, 2, 1, 1, 1, 1]
def pv_c14 : List ℕ := [1, 1, 1, 1, 1, 16, 16, 16, 16]
def t_c14 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -96
  | 0, 1 => 14
  | 0, 2 => -1
  | 0, 4 => 4
  | 1, 0 => 45
  | 1, 1 => -4
  | 1, 4 => -1
  | 2, 0 => -14
  | 4, 1 => 2
  | 4, 2 => 1
  | 5, 0 => 11
  | 5, 1 => -4
  | 5, 2 => -4
  | 5, 4 => 1
  | _, _ => 0
theorem c14_s0 : allBin (lightOK w_c14 6 t_c14 pv_c14) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c14_s1 : allBin (lightOK w_c14 6 t_c14 pv_c14) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c14_slices : ∀ j < 2, allBin (lightOK w_c14 6 t_c14 pv_c14) 8 (2 ^ 8 * j) = true
  | 0, _ => c14_s0
  | 1, _ => c14_s1
  | j + 2, h => absurd h (by omega)
theorem c14_gap : 0 < sumBin (low w_c14.length (fun x => t_c14 (dot pv_c14 x))) w_c14.length 0 := by
  decide +kernel
theorem infeasible_d6_w2x5_1x4 : ¬ Feasible [2, 2, 2, 2, 2, 1, 1, 1, 1] 6 :=
  no_outer w_c14 pv_c14 t_c14 6 rfl
    (fun S hS => all_of_slices _ 8 2 c14_slices S (lt_of_lt_of_eq hS (by decide))) c14_gap

/-! ### Weights [5, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 8) -/

def w_c15 : List ℕ := [5, 1, 1, 1, 1, 1, 1]
def pv_c15 : List ℕ := [1, 16, 16, 16, 16, 16, 16]
def t_c15 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 2
  | 0, 6 => -2
  | 1, 0 => 10
  | 1, 1 => -2
  | 1, 6 => 2
  | _, _ => 0
theorem c15_s0 : allBin (lightOK w_c15 6 t_c15 pv_c15) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c15_slices : ∀ j < 1, allBin (lightOK w_c15 6 t_c15 pv_c15) 7 (2 ^ 7 * j) = true
  | 0, _ => c15_s0
  | j + 1, h => absurd h (by omega)
theorem c15_gap : 0 < sumBin (low w_c15.length (fun x => t_c15 (dot pv_c15 x))) w_c15.length 0 := by
  decide +kernel
theorem infeasible_d6_w5_1x6 : ¬ Feasible [5, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c15 pv_c15 t_c15 6 rfl
    (fun S hS => all_of_slices _ 7 1 c15_slices S (lt_of_lt_of_eq hS (by decide))) c15_gap

/-! ### Weights [3, 3, 1, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 12) -/

def w_c16 : List ℕ := [3, 3, 1, 1, 1, 1, 1, 1, 1]
def pv_c16 : List ℕ := [1, 1, 16, 16, 16, 16, 16, 16, 16]
def t_c16 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -76
  | 0, 1 => 16
  | 0, 2 => -2
  | 0, 6 => 2
  | 0, 7 => -8
  | 1, 0 => 56
  | 1, 1 => -8
  | 2, 0 => -36
  | 2, 2 => 2
  | 2, 6 => -2
  | 2, 7 => 8
  | _, _ => 0
theorem c16_s0 : allBin (lightOK w_c16 6 t_c16 pv_c16) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c16_s1 : allBin (lightOK w_c16 6 t_c16 pv_c16) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c16_slices : ∀ j < 2, allBin (lightOK w_c16 6 t_c16 pv_c16) 8 (2 ^ 8 * j) = true
  | 0, _ => c16_s0
  | 1, _ => c16_s1
  | j + 2, h => absurd h (by omega)
theorem c16_gap : 0 < sumBin (low w_c16.length (fun x => t_c16 (dot pv_c16 x))) w_c16.length 0 := by
  decide +kernel
theorem infeasible_d6_w3x2_1x7 : ¬ Feasible [3, 3, 1, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c16 pv_c16 t_c16 6 rfl
    (fun S hS => all_of_slices _ 8 2 c16_slices S (lt_of_lt_of_eq hS (by decide))) c16_gap

/-! ### Weights [4, 2, 1, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 35) -/

def w_c17 : List ℕ := [4, 2, 1, 1, 1, 1, 1, 1, 1]
def pv_c17 : List ℕ := [1, 16, 256, 256, 256, 256, 256, 256, 256]
def t_c17 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -82
  | 0, 0, 1 => 11
  | 0, 0, 7 => 5
  | 0, 1, 0 => 42
  | 0, 1, 1 => -1
  | 0, 1, 3 => -1
  | 1, 0, 0 => 82
  | 1, 0, 1 => -11
  | 1, 0, 7 => -5
  | 1, 1, 0 => -42
  | 1, 1, 1 => 1
  | 1, 1, 3 => 1
  | _, _, _ => 0
theorem c17_s0 : allBin (lightOK w_c17 6 t_c17 pv_c17) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c17_s1 : allBin (lightOK w_c17 6 t_c17 pv_c17) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c17_slices : ∀ j < 2, allBin (lightOK w_c17 6 t_c17 pv_c17) 8 (2 ^ 8 * j) = true
  | 0, _ => c17_s0
  | 1, _ => c17_s1
  | j + 2, h => absurd h (by omega)
theorem c17_gap : 0 < sumBin (low w_c17.length (fun x => t_c17 (dot pv_c17 x))) w_c17.length 0 := by
  decide +kernel
theorem infeasible_d6_w4_2_1x7 : ¬ Feasible [4, 2, 1, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c17 pv_c17 t_c17 6 rfl
    (fun S hS => all_of_slices _ 8 2 c17_slices S (lt_of_lt_of_eq hS (by decide))) c17_gap

/-! ### Weights [3, 2, 2, 1, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 6) -/

def w_c18 : List ℕ := [3, 2, 2, 1, 1, 1, 1, 1, 1, 1]
def pv_c18 : List ℕ := [1, 16, 16, 256, 256, 256, 256, 256, 256, 256]
def t_c18 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -24
  | 0, 0, 1 => 2
  | 0, 0, 7 => -2
  | 0, 1, 0 => 12
  | 0, 2, 1 => -2
  | 0, 2, 7 => 2
  | 1, 0, 0 => 24
  | 1, 0, 1 => -2
  | 1, 0, 7 => 2
  | 1, 1, 0 => -12
  | 1, 2, 1 => 2
  | 1, 2, 7 => -2
  | _, _, _ => 0
theorem c18_s0 : allBin (lightOK w_c18 6 t_c18 pv_c18) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c18_s1 : allBin (lightOK w_c18 6 t_c18 pv_c18) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c18_s2 : allBin (lightOK w_c18 6 t_c18 pv_c18) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c18_s3 : allBin (lightOK w_c18 6 t_c18 pv_c18) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c18_slices : ∀ j < 4, allBin (lightOK w_c18 6 t_c18 pv_c18) 8 (2 ^ 8 * j) = true
  | 0, _ => c18_s0
  | 1, _ => c18_s1
  | 2, _ => c18_s2
  | 3, _ => c18_s3
  | j + 4, h => absurd h (by omega)
theorem c18_gap : 0 < sumBin (low w_c18.length (fun x => t_c18 (dot pv_c18 x))) w_c18.length 0 := by
  decide +kernel
theorem infeasible_d6_w3_2x2_1x7 : ¬ Feasible [3, 2, 2, 1, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c18 pv_c18 t_c18 6 rfl
    (fun S hS => all_of_slices _ 8 4 c18_slices S (lt_of_lt_of_eq hS (by decide))) c18_gap

/-! ### Weights [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 48) -/

def w_c19 : List ℕ := [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]
def pv_c19 : List ℕ := [1, 1, 1, 1, 16, 16, 16, 16, 16, 16, 16]
def t_c19 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -1000
  | 0, 1 => 171
  | 0, 2 => -16
  | 0, 6 => -1
  | 0, 7 => 31
  | 1, 0 => 465
  | 1, 1 => -49
  | 1, 6 => -1
  | 2, 0 => -145
  | 2, 3 => 1
  | 2, 7 => -5
  | 3, 2 => 4
  | 3, 3 => 1
  | 3, 7 => -4
  | 4, 0 => 10
  | 4, 1 => 25
  | 4, 3 => -10
  | 4, 6 => 5
  | 4, 7 => 15
  | _, _ => 0
theorem c19_s0 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c19_s1 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c19_s2 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c19_s3 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c19_s4 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c19_s5 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c19_s6 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c19_s7 : allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c19_slices : ∀ j < 8, allBin (lightOK w_c19 6 t_c19 pv_c19) 8 (2 ^ 8 * j) = true
  | 0, _ => c19_s0
  | 1, _ => c19_s1
  | 2, _ => c19_s2
  | 3, _ => c19_s3
  | 4, _ => c19_s4
  | 5, _ => c19_s5
  | 6, _ => c19_s6
  | 7, _ => c19_s7
  | j + 8, h => absurd h (by omega)
theorem c19_gap : 0 < sumBin (low w_c19.length (fun x => t_c19 (dot pv_c19 x))) w_c19.length 0 := by
  decide +kernel
theorem infeasible_d6_w2x4_1x7 : ¬ Feasible [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c19 pv_c19 t_c19 6 rfl
    (fun S hS => all_of_slices _ 8 8 c19_slices S (lt_of_lt_of_eq hS (by decide))) c19_gap

/-! ### Weights [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 40) -/

def w_c20 : List ℕ := [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c20 : List ℕ := [1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
def t_c20 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -168
  | 0, 1 => 28
  | 0, 3 => -1
  | 0, 10 => 8
  | 1, 0 => 168
  | 1, 1 => -28
  | 1, 3 => 1
  | 1, 10 => -8
  | _, _ => 0
theorem c20_s0 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c20_s1 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c20_s2 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c20_s3 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c20_s4 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c20_s5 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c20_s6 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c20_s7 : allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c20_slices : ∀ j < 8, allBin (lightOK w_c20 6 t_c20 pv_c20) 8 (2 ^ 8 * j) = true
  | 0, _ => c20_s0
  | 1, _ => c20_s1
  | 2, _ => c20_s2
  | 3, _ => c20_s3
  | 4, _ => c20_s4
  | 5, _ => c20_s5
  | 6, _ => c20_s6
  | 7, _ => c20_s7
  | j + 8, h => absurd h (by omega)
theorem c20_gap : 0 < sumBin (low w_c20.length (fun x => t_c20 (dot pv_c20 x))) w_c20.length 0 := by
  decide +kernel
theorem infeasible_d6_w4_1x10 : ¬ Feasible [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c20 pv_c20 t_c20 6 rfl
    (fun S hS => all_of_slices _ 8 8 c20_slices S (lt_of_lt_of_eq hS (by decide))) c20_gap

/-! ### Weights [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 6 (forced lower bound 1) -/

def w_c21 : List ℕ := [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c21 : List ℕ := [1, 16, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256]
def t_c21 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -63
  | 0, 0, 1 => 7
  | 0, 0, 10 => -7
  | 0, 1, 0 => 35
  | 0, 1, 2 => -1
  | 0, 1, 9 => 1
  | 1, 0, 0 => 63
  | 1, 0, 1 => -7
  | 1, 0, 10 => 7
  | 1, 1, 0 => -35
  | 1, 1, 2 => 1
  | 1, 1, 9 => -1
  | _, _, _ => 0
theorem c21_s0 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c21_s1 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c21_s2 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c21_s3 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c21_s4 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c21_s5 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c21_s6 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c21_s7 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c21_s8 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 8) = true := by decide +kernel
theorem c21_s9 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 9) = true := by decide +kernel
theorem c21_s10 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 10) = true := by decide +kernel
theorem c21_s11 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 11) = true := by decide +kernel
theorem c21_s12 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 12) = true := by decide +kernel
theorem c21_s13 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 13) = true := by decide +kernel
theorem c21_s14 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 14) = true := by decide +kernel
theorem c21_s15 : allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * 15) = true := by decide +kernel
theorem c21_slices : ∀ j < 16, allBin (lightOK w_c21 6 t_c21 pv_c21) 8 (2 ^ 8 * j) = true
  | 0, _ => c21_s0
  | 1, _ => c21_s1
  | 2, _ => c21_s2
  | 3, _ => c21_s3
  | 4, _ => c21_s4
  | 5, _ => c21_s5
  | 6, _ => c21_s6
  | 7, _ => c21_s7
  | 8, _ => c21_s8
  | 9, _ => c21_s9
  | 10, _ => c21_s10
  | 11, _ => c21_s11
  | 12, _ => c21_s12
  | 13, _ => c21_s13
  | 14, _ => c21_s14
  | 15, _ => c21_s15
  | j + 16, h => absurd h (by omega)
theorem c21_gap : 0 < sumBin (low w_c21.length (fun x => t_c21 (dot pv_c21 x))) w_c21.length 0 := by
  decide +kernel
theorem infeasible_d6_w3_2_1x10 : ¬ Feasible [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 6 :=
  no_outer w_c21 pv_c21 t_c21 6 rfl
    (fun S hS => all_of_slices _ 8 16 c21_slices S (lt_of_lt_of_eq hS (by decide))) c21_gap

/-! ### Weights [3, 3, 1, 1], degree bound 5 (forced lower bound 10) -/

def w_c22 : List ℕ := [3, 3, 1, 1]
def pv_c22 : List ℕ := [1, 1, 16, 16]
def t_c22 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 1, 0 => 10
  | 2, 0 => -10
  | _, _ => 0
theorem c22_s0 : allBin (lightOK w_c22 5 t_c22 pv_c22) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c22_slices : ∀ j < 1, allBin (lightOK w_c22 5 t_c22 pv_c22) 4 (2 ^ 4 * j) = true
  | 0, _ => c22_s0
  | j + 1, h => absurd h (by omega)
theorem c22_gap : 0 < sumBin (low w_c22.length (fun x => t_c22 (dot pv_c22 x))) w_c22.length 0 := by
  decide +kernel
theorem infeasible_d5_w3x2_1x2 : ¬ Feasible [3, 3, 1, 1] 5 :=
  no_outer w_c22 pv_c22 t_c22 5 rfl
    (fun S hS => all_of_slices _ 4 1 c22_slices S (lt_of_lt_of_eq hS (by decide))) c22_gap

/-! ### Weights [4, 2, 1, 1], degree bound 5 (forced lower bound 10) -/

def w_c23 : List ℕ := [4, 2, 1, 1]
def pv_c23 : List ℕ := [1, 16, 256, 256]
def t_c23 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 10
  | 1, 0, 0 => 10
  | 1, 1, 0 => -10
  | _, _, _ => 0
theorem c23_s0 : allBin (lightOK w_c23 5 t_c23 pv_c23) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c23_slices : ∀ j < 1, allBin (lightOK w_c23 5 t_c23 pv_c23) 4 (2 ^ 4 * j) = true
  | 0, _ => c23_s0
  | j + 1, h => absurd h (by omega)
theorem c23_gap : 0 < sumBin (low w_c23.length (fun x => t_c23 (dot pv_c23 x))) w_c23.length 0 := by
  decide +kernel
theorem infeasible_d5_w4_2_1x2 : ¬ Feasible [4, 2, 1, 1] 5 :=
  no_outer w_c23 pv_c23 t_c23 5 rfl
    (fun S hS => all_of_slices _ 4 1 c23_slices S (lt_of_lt_of_eq hS (by decide))) c23_gap

/-! ### Weights [3, 2, 2, 1, 1], degree bound 5 (forced lower bound 4) -/

def w_c24 : List ℕ := [3, 2, 2, 1, 1]
def pv_c24 : List ℕ := [1, 16, 16, 256, 256]
def t_c24 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -8
  | 0, 0, 1 => 2
  | 0, 1, 0 => 4
  | 0, 2, 1 => -2
  | 1, 0, 0 => 8
  | 1, 0, 1 => -2
  | 1, 1, 0 => -4
  | 1, 2, 1 => 2
  | _, _, _ => 0
theorem c24_s0 : allBin (lightOK w_c24 5 t_c24 pv_c24) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c24_slices : ∀ j < 1, allBin (lightOK w_c24 5 t_c24 pv_c24) 5 (2 ^ 5 * j) = true
  | 0, _ => c24_s0
  | j + 1, h => absurd h (by omega)
theorem c24_gap : 0 < sumBin (low w_c24.length (fun x => t_c24 (dot pv_c24 x))) w_c24.length 0 := by
  decide +kernel
theorem infeasible_d5_w3_2x2_1x2 : ¬ Feasible [3, 2, 2, 1, 1] 5 :=
  no_outer w_c24 pv_c24 t_c24 5 rfl
    (fun S hS => all_of_slices _ 5 1 c24_slices S (lt_of_lt_of_eq hS (by decide))) c24_gap

/-! ### Weights [2, 2, 2, 2, 1, 1], degree bound 5 (forced lower bound 6) -/

def w_c25 : List ℕ := [2, 2, 2, 2, 1, 1]
def pv_c25 : List ℕ := [1, 1, 1, 1, 16, 16]
def t_c25 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -9
  | 1, 0 => 6
  | 2, 0 => -3
  | 4, 0 => 3
  | _, _ => 0
theorem c25_s0 : allBin (lightOK w_c25 5 t_c25 pv_c25) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c25_slices : ∀ j < 1, allBin (lightOK w_c25 5 t_c25 pv_c25) 6 (2 ^ 6 * j) = true
  | 0, _ => c25_s0
  | j + 1, h => absurd h (by omega)
theorem c25_gap : 0 < sumBin (low w_c25.length (fun x => t_c25 (dot pv_c25 x))) w_c25.length 0 := by
  decide +kernel
theorem infeasible_d5_w2x4_1x2 : ¬ Feasible [2, 2, 2, 2, 1, 1] 5 :=
  no_outer w_c25 pv_c25 t_c25 5 rfl
    (fun S hS => all_of_slices _ 6 1 c25_slices S (lt_of_lt_of_eq hS (by decide))) c25_gap

/-! ### Weights [4, 1, 1, 1, 1, 1], degree bound 5 (forced lower bound 6) -/

def w_c26 : List ℕ := [4, 1, 1, 1, 1, 1]
def pv_c26 : List ℕ := [1, 16, 16, 16, 16, 16]
def t_c26 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -8
  | 0, 1 => 2
  | 0, 5 => -2
  | 1, 0 => 8
  | 1, 1 => -2
  | 1, 5 => 2
  | _, _ => 0
theorem c26_s0 : allBin (lightOK w_c26 5 t_c26 pv_c26) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c26_slices : ∀ j < 1, allBin (lightOK w_c26 5 t_c26 pv_c26) 6 (2 ^ 6 * j) = true
  | 0, _ => c26_s0
  | j + 1, h => absurd h (by omega)
theorem c26_gap : 0 < sumBin (low w_c26.length (fun x => t_c26 (dot pv_c26 x))) w_c26.length 0 := by
  decide +kernel
theorem infeasible_d5_w4_1x5 : ¬ Feasible [4, 1, 1, 1, 1, 1] 5 :=
  no_outer w_c26 pv_c26 t_c26 5 rfl
    (fun S hS => all_of_slices _ 6 1 c26_slices S (lt_of_lt_of_eq hS (by decide))) c26_gap

/-! ### Weights [3, 2, 1, 1, 1, 1, 1], degree bound 5 (forced lower bound 8) -/

def w_c27 : List ℕ := [3, 2, 1, 1, 1, 1, 1]
def pv_c27 : List ℕ := [1, 16, 256, 256, 256, 256, 256]
def t_c27 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -30
  | 0, 0, 1 => 6
  | 0, 1, 0 => 18
  | 0, 1, 2 => -2
  | 0, 1, 5 => 2
  | 1, 0, 0 => 30
  | 1, 0, 1 => -6
  | 1, 1, 0 => -18
  | 1, 1, 2 => 2
  | 1, 1, 5 => -2
  | _, _, _ => 0
theorem c27_s0 : allBin (lightOK w_c27 5 t_c27 pv_c27) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c27_slices : ∀ j < 1, allBin (lightOK w_c27 5 t_c27 pv_c27) 7 (2 ^ 7 * j) = true
  | 0, _ => c27_s0
  | j + 1, h => absurd h (by omega)
theorem c27_gap : 0 < sumBin (low w_c27.length (fun x => t_c27 (dot pv_c27 x))) w_c27.length 0 := by
  decide +kernel
theorem infeasible_d5_w3_2_1x5 : ¬ Feasible [3, 2, 1, 1, 1, 1, 1] 5 :=
  no_outer w_c27 pv_c27 t_c27 5 rfl
    (fun S hS => all_of_slices _ 7 1 c27_slices S (lt_of_lt_of_eq hS (by decide))) c27_gap

/-! ### Weights [2, 2, 2, 1, 1, 1, 1, 1], degree bound 5 (forced lower bound 2) -/

def w_c28 : List ℕ := [2, 2, 2, 1, 1, 1, 1, 1]
def pv_c28 : List ℕ := [1, 1, 1, 16, 16, 16, 16, 16]
def t_c28 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 2
  | 0, 5 => -1
  | 1, 0 => 6
  | 1, 1 => -1
  | 2, 0 => -2
  | 2, 5 => 1
  | 3, 0 => -2
  | 3, 1 => 1
  | 3, 5 => -2
  | _, _ => 0
theorem c28_s0 : allBin (lightOK w_c28 5 t_c28 pv_c28) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c28_slices : ∀ j < 1, allBin (lightOK w_c28 5 t_c28 pv_c28) 8 (2 ^ 8 * j) = true
  | 0, _ => c28_s0
  | j + 1, h => absurd h (by omega)
theorem c28_gap : 0 < sumBin (low w_c28.length (fun x => t_c28 (dot pv_c28 x))) w_c28.length 0 := by
  decide +kernel
theorem infeasible_d5_w2x3_1x5 : ¬ Feasible [2, 2, 2, 1, 1, 1, 1, 1] 5 :=
  no_outer w_c28 pv_c28 t_c28 5 rfl
    (fun S hS => all_of_slices _ 8 1 c28_slices S (lt_of_lt_of_eq hS (by decide))) c28_gap

/-! ### Weights [3, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 5 (forced lower bound 12) -/

def w_c29 : List ℕ := [3, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c29 : List ℕ := [1, 16, 16, 16, 16, 16, 16, 16, 16]
def t_c29 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -99
  | 0, 1 => 19
  | 0, 4 => -1
  | 0, 7 => 1
  | 0, 8 => 9
  | 1, 0 => 99
  | 1, 1 => -19
  | 1, 4 => 1
  | 1, 7 => -1
  | 1, 8 => -9
  | _, _ => 0
theorem c29_s0 : allBin (lightOK w_c29 5 t_c29 pv_c29) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c29_s1 : allBin (lightOK w_c29 5 t_c29 pv_c29) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c29_slices : ∀ j < 2, allBin (lightOK w_c29 5 t_c29 pv_c29) 8 (2 ^ 8 * j) = true
  | 0, _ => c29_s0
  | 1, _ => c29_s1
  | j + 2, h => absurd h (by omega)
theorem c29_gap : 0 < sumBin (low w_c29.length (fun x => t_c29 (dot pv_c29 x))) w_c29.length 0 := by
  decide +kernel
theorem infeasible_d5_w3_1x8 : ¬ Feasible [3, 1, 1, 1, 1, 1, 1, 1, 1] 5 :=
  no_outer w_c29 pv_c29 t_c29 5 rfl
    (fun S hS => all_of_slices _ 8 2 c29_slices S (lt_of_lt_of_eq hS (by decide))) c29_gap

/-! ### Weights [2, 2, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 5 (forced lower bound 8) -/

def w_c30 : List ℕ := [2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c30 : List ℕ := [1, 1, 16, 16, 16, 16, 16, 16, 16, 16]
def t_c30 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -100
  | 0, 1 => 20
  | 0, 2 => -2
  | 0, 7 => 2
  | 0, 8 => -20
  | 1, 0 => 70
  | 1, 1 => -10
  | 1, 8 => 10
  | 2, 0 => -40
  | 2, 2 => 2
  | 2, 7 => -2
  | _, _ => 0
theorem c30_s0 : allBin (lightOK w_c30 5 t_c30 pv_c30) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c30_s1 : allBin (lightOK w_c30 5 t_c30 pv_c30) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c30_s2 : allBin (lightOK w_c30 5 t_c30 pv_c30) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c30_s3 : allBin (lightOK w_c30 5 t_c30 pv_c30) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c30_slices : ∀ j < 4, allBin (lightOK w_c30 5 t_c30 pv_c30) 8 (2 ^ 8 * j) = true
  | 0, _ => c30_s0
  | 1, _ => c30_s1
  | 2, _ => c30_s2
  | 3, _ => c30_s3
  | j + 4, h => absurd h (by omega)
theorem c30_gap : 0 < sumBin (low w_c30.length (fun x => t_c30 (dot pv_c30 x))) w_c30.length 0 := by
  decide +kernel
theorem infeasible_d5_w2x2_1x8 : ¬ Feasible [2, 2, 1, 1, 1, 1, 1, 1, 1, 1] 5 :=
  no_outer w_c30 pv_c30 t_c30 5 rfl
    (fun S hS => all_of_slices _ 8 4 c30_slices S (lt_of_lt_of_eq hS (by decide))) c30_gap

/-! ### Weights [6, 3], degree bound 7 (forced lower bound 10) -/

def w_c31 : List ℕ := [6, 3]
def pv_c31 : List ℕ := [1, 16]
def t_c31 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 10
  | 1, 0 => 10
  | 1, 1 => -10
  | _, _ => 0
theorem c31_s0 : allBin (lightOK w_c31 7 t_c31 pv_c31) 2 (2 ^ 2 * 0) = true := by decide +kernel
theorem c31_slices : ∀ j < 1, allBin (lightOK w_c31 7 t_c31 pv_c31) 2 (2 ^ 2 * j) = true
  | 0, _ => c31_s0
  | j + 1, h => absurd h (by omega)
theorem c31_gap : 0 < sumBin (low w_c31.length (fun x => t_c31 (dot pv_c31 x))) w_c31.length 0 := by
  decide +kernel
theorem infeasible_d7_w6_3 : ¬ Feasible [6, 3] 7 :=
  no_outer w_c31 pv_c31 t_c31 7 rfl
    (fun S hS => all_of_slices _ 2 1 c31_slices S (lt_of_lt_of_eq hS (by decide))) c31_gap

/-! ### Weights [4, 4, 3], degree bound 7 (forced lower bound 10) -/

def w_c32 : List ℕ := [4, 4, 3]
def pv_c32 : List ℕ := [1, 1, 16]
def t_c32 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 1, 0 => 10
  | 2, 0 => -10
  | _, _ => 0
theorem c32_s0 : allBin (lightOK w_c32 7 t_c32 pv_c32) 3 (2 ^ 3 * 0) = true := by decide +kernel
theorem c32_slices : ∀ j < 1, allBin (lightOK w_c32 7 t_c32 pv_c32) 3 (2 ^ 3 * j) = true
  | 0, _ => c32_s0
  | j + 1, h => absurd h (by omega)
theorem c32_gap : 0 < sumBin (low w_c32.length (fun x => t_c32 (dot pv_c32 x))) w_c32.length 0 := by
  decide +kernel
theorem infeasible_d7_w4x2_3 : ¬ Feasible [4, 4, 3] 7 :=
  no_outer w_c32 pv_c32 t_c32 7 rfl
    (fun S hS => all_of_slices _ 3 1 c32_slices S (lt_of_lt_of_eq hS (by decide))) c32_gap

/-! ### Weights [3, 3, 3, 3], degree bound 7 (forced lower bound 6) -/

def w_c33 : List ℕ := [3, 3, 3, 3]
def pv_c33 : List ℕ := [1, 1, 1, 1]
def t_c33 (acc : ℕ) : ℤ :=
  match acc % 16 with
  | 0 => -9
  | 1 => 6
  | 2 => -3
  | 4 => 3
  | _ => 0
theorem c33_s0 : allBin (lightOK w_c33 7 t_c33 pv_c33) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c33_slices : ∀ j < 1, allBin (lightOK w_c33 7 t_c33 pv_c33) 4 (2 ^ 4 * j) = true
  | 0, _ => c33_s0
  | j + 1, h => absurd h (by omega)
theorem c33_gap : 0 < sumBin (low w_c33.length (fun x => t_c33 (dot pv_c33 x))) w_c33.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x4 : ¬ Feasible [3, 3, 3, 3] 7 :=
  no_outer w_c33 pv_c33 t_c33 7 rfl
    (fun S hS => all_of_slices _ 4 1 c33_slices S (lt_of_lt_of_eq hS (by decide))) c33_gap

/-! ### Weights [4, 3, 3, 2], degree bound 7 (forced lower bound 6) -/

def w_c34 : List ℕ := [4, 3, 3, 2]
def pv_c34 : List ℕ := [1, 16, 16, 256]
def t_c34 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 0, 1 => 6
  | 0, 1, 0 => 7
  | 0, 1, 1 => -3
  | 0, 2, 0 => -4
  | 1, 0, 0 => 7
  | 1, 0, 1 => -3
  | 1, 1, 0 => -4
  | 1, 2, 0 => 1
  | 1, 2, 1 => 3
  | _, _, _ => 0
theorem c34_s0 : allBin (lightOK w_c34 7 t_c34 pv_c34) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c34_slices : ∀ j < 1, allBin (lightOK w_c34 7 t_c34 pv_c34) 4 (2 ^ 4 * j) = true
  | 0, _ => c34_s0
  | j + 1, h => absurd h (by omega)
theorem c34_gap : 0 < sumBin (low w_c34.length (fun x => t_c34 (dot pv_c34 x))) w_c34.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_3x2_2 : ¬ Feasible [4, 3, 3, 2] 7 :=
  no_outer w_c34 pv_c34 t_c34 7 rfl
    (fun S hS => all_of_slices _ 4 1 c34_slices S (lt_of_lt_of_eq hS (by decide))) c34_gap

/-! ### Weights [6, 2, 2], degree bound 7 (forced lower bound 10) -/

def w_c35 : List ℕ := [6, 2, 2]
def pv_c35 : List ℕ := [1, 16, 16]
def t_c35 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 5
  | 1, 0 => 10
  | 1, 1 => -5
  | _, _ => 0
theorem c35_s0 : allBin (lightOK w_c35 7 t_c35 pv_c35) 3 (2 ^ 3 * 0) = true := by decide +kernel
theorem c35_slices : ∀ j < 1, allBin (lightOK w_c35 7 t_c35 pv_c35) 3 (2 ^ 3 * j) = true
  | 0, _ => c35_s0
  | j + 1, h => absurd h (by omega)
theorem c35_gap : 0 < sumBin (low w_c35.length (fun x => t_c35 (dot pv_c35 x))) w_c35.length 0 := by
  decide +kernel
theorem infeasible_d7_w6_2x2 : ¬ Feasible [6, 2, 2] 7 :=
  no_outer w_c35 pv_c35 t_c35 7 rfl
    (fun S hS => all_of_slices _ 3 1 c35_slices S (lt_of_lt_of_eq hS (by decide))) c35_gap

/-! ### Weights [4, 4, 2, 2], degree bound 7 (forced lower bound 10) -/

def w_c36 : List ℕ := [4, 4, 2, 2]
def pv_c36 : List ℕ := [1, 1, 16, 16]
def t_c36 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 1, 0 => 10
  | 2, 0 => -10
  | _, _ => 0
theorem c36_s0 : allBin (lightOK w_c36 7 t_c36 pv_c36) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c36_slices : ∀ j < 1, allBin (lightOK w_c36 7 t_c36 pv_c36) 4 (2 ^ 4 * j) = true
  | 0, _ => c36_s0
  | j + 1, h => absurd h (by omega)
theorem c36_gap : 0 < sumBin (low w_c36.length (fun x => t_c36 (dot pv_c36 x))) w_c36.length 0 := by
  decide +kernel
theorem infeasible_d7_w4x2_2x2 : ¬ Feasible [4, 4, 2, 2] 7 :=
  no_outer w_c36 pv_c36 t_c36 7 rfl
    (fun S hS => all_of_slices _ 4 1 c36_slices S (lt_of_lt_of_eq hS (by decide))) c36_gap

/-! ### Weights [3, 3, 3, 2, 2], degree bound 7 (forced lower bound 6) -/

def w_c37 : List ℕ := [3, 3, 3, 2, 2]
def pv_c37 : List ℕ := [1, 1, 1, 16, 16]
def t_c37 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 4
  | 1, 0 => 6
  | 1, 1 => -2
  | 2, 0 => -2
  | 3, 0 => -2
  | 3, 1 => 2
  | _, _ => 0
theorem c37_s0 : allBin (lightOK w_c37 7 t_c37 pv_c37) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c37_slices : ∀ j < 1, allBin (lightOK w_c37 7 t_c37 pv_c37) 5 (2 ^ 5 * j) = true
  | 0, _ => c37_s0
  | j + 1, h => absurd h (by omega)
theorem c37_gap : 0 < sumBin (low w_c37.length (fun x => t_c37 (dot pv_c37 x))) w_c37.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x3_2x2 : ¬ Feasible [3, 3, 3, 2, 2] 7 :=
  no_outer w_c37 pv_c37 t_c37 7 rfl
    (fun S hS => all_of_slices _ 5 1 c37_slices S (lt_of_lt_of_eq hS (by decide))) c37_gap

/-! ### Weights [4, 3, 2, 2, 2], degree bound 7 (forced lower bound 6) -/

def w_c38 : List ℕ := [4, 3, 2, 2, 2]
def pv_c38 : List ℕ := [1, 16, 256, 256, 256]
def t_c38 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -9
  | 0, 0, 1 => 3
  | 0, 1, 0 => 3
  | 0, 1, 3 => -3
  | 1, 0, 0 => 9
  | 1, 0, 1 => -3
  | 1, 1, 0 => -3
  | 1, 1, 3 => 3
  | _, _, _ => 0
theorem c38_s0 : allBin (lightOK w_c38 7 t_c38 pv_c38) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c38_slices : ∀ j < 1, allBin (lightOK w_c38 7 t_c38 pv_c38) 5 (2 ^ 5 * j) = true
  | 0, _ => c38_s0
  | j + 1, h => absurd h (by omega)
theorem c38_gap : 0 < sumBin (low w_c38.length (fun x => t_c38 (dot pv_c38 x))) w_c38.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_3_2x3 : ¬ Feasible [4, 3, 2, 2, 2] 7 :=
  no_outer w_c38 pv_c38 t_c38 7 rfl
    (fun S hS => all_of_slices _ 5 1 c38_slices S (lt_of_lt_of_eq hS (by decide))) c38_gap

/-! ### Weights [3, 3, 2, 2, 2, 2], degree bound 7 (forced lower bound 2) -/

def w_c39 : List ℕ := [3, 3, 2, 2, 2, 2]
def pv_c39 : List ℕ := [1, 1, 16, 16, 16, 16]
def t_c39 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -8
  | 0, 1 => 3
  | 0, 2 => -1
  | 0, 4 => 2
  | 1, 0 => 5
  | 1, 1 => -1
  | 1, 4 => -1
  | 2, 0 => -3
  | 2, 3 => 1
  | 2, 4 => -1
  | _, _ => 0
theorem c39_s0 : allBin (lightOK w_c39 7 t_c39 pv_c39) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c39_slices : ∀ j < 1, allBin (lightOK w_c39 7 t_c39 pv_c39) 6 (2 ^ 6 * j) = true
  | 0, _ => c39_s0
  | j + 1, h => absurd h (by omega)
theorem c39_gap : 0 < sumBin (low w_c39.length (fun x => t_c39 (dot pv_c39 x))) w_c39.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x2_2x4 : ¬ Feasible [3, 3, 2, 2, 2, 2] 7 :=
  no_outer w_c39 pv_c39 t_c39 7 rfl
    (fun S hS => all_of_slices _ 6 1 c39_slices S (lt_of_lt_of_eq hS (by decide))) c39_gap

/-! ### Weights [4, 2, 2, 2, 2, 2], degree bound 7 (forced lower bound 6) -/

def w_c40 : List ℕ := [4, 2, 2, 2, 2, 2]
def pv_c40 : List ℕ := [1, 16, 16, 16, 16, 16]
def t_c40 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -8
  | 0, 1 => 2
  | 0, 5 => -2
  | 1, 0 => 8
  | 1, 1 => -2
  | 1, 5 => 2
  | _, _ => 0
theorem c40_s0 : allBin (lightOK w_c40 7 t_c40 pv_c40) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c40_slices : ∀ j < 1, allBin (lightOK w_c40 7 t_c40 pv_c40) 6 (2 ^ 6 * j) = true
  | 0, _ => c40_s0
  | j + 1, h => absurd h (by omega)
theorem c40_gap : 0 < sumBin (low w_c40.length (fun x => t_c40 (dot pv_c40 x))) w_c40.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_2x5 : ¬ Feasible [4, 2, 2, 2, 2, 2] 7 :=
  no_outer w_c40 pv_c40 t_c40 7 rfl
    (fun S hS => all_of_slices _ 6 1 c40_slices S (lt_of_lt_of_eq hS (by decide))) c40_gap

/-! ### Weights [3, 2, 2, 2, 2, 2, 2], degree bound 7 (forced lower bound 3) -/

def w_c41 : List ℕ := [3, 2, 2, 2, 2, 2, 2]
def pv_c41 : List ℕ := [1, 16, 16, 16, 16, 16, 16]
def t_c41 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 4
  | 0, 2 => -1
  | 0, 6 => 1
  | 1, 0 => 4
  | 1, 1 => -1
  | 1, 5 => 1
  | 1, 6 => -4
  | _, _ => 0
theorem c41_s0 : allBin (lightOK w_c41 7 t_c41 pv_c41) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c41_slices : ∀ j < 1, allBin (lightOK w_c41 7 t_c41 pv_c41) 7 (2 ^ 7 * j) = true
  | 0, _ => c41_s0
  | j + 1, h => absurd h (by omega)
theorem c41_gap : 0 < sumBin (low w_c41.length (fun x => t_c41 (dot pv_c41 x))) w_c41.length 0 := by
  decide +kernel
theorem infeasible_d7_w3_2x6 : ¬ Feasible [3, 2, 2, 2, 2, 2, 2] 7 :=
  no_outer w_c41 pv_c41 t_c41 7 rfl
    (fun S hS => all_of_slices _ 7 1 c41_slices S (lt_of_lt_of_eq hS (by decide))) c41_gap

/-! ### Weights [2, 2, 2, 2, 2, 2, 2, 2], degree bound 7 (forced lower bound 14) -/

def w_c42 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2]
def pv_c42 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1]
def t_c42 (acc : ℕ) : ℤ :=
  match acc % 16 with
  | 0 => -30
  | 1 => 10
  | 2 => -2
  | 7 => 2
  | 8 => -10
  | _ => 0
theorem c42_s0 : allBin (lightOK w_c42 7 t_c42 pv_c42) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c42_slices : ∀ j < 1, allBin (lightOK w_c42 7 t_c42 pv_c42) 8 (2 ^ 8 * j) = true
  | 0, _ => c42_s0
  | j + 1, h => absurd h (by omega)
theorem c42_gap : 0 < sumBin (low w_c42.length (fun x => t_c42 (dot pv_c42 x))) w_c42.length 0 := by
  decide +kernel
theorem infeasible_d7_w2x8 : ¬ Feasible [2, 2, 2, 2, 2, 2, 2, 2] 7 :=
  no_outer w_c42 pv_c42 t_c42 7 rfl
    (fun S hS => all_of_slices _ 8 1 c42_slices S (lt_of_lt_of_eq hS (by decide))) c42_gap

/-! ### Weights [5, 4, 1, 1], degree bound 7 (forced lower bound 10) -/

def w_c43 : List ℕ := [5, 4, 1, 1]
def pv_c43 : List ℕ := [1, 16, 256, 256]
def t_c43 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 10
  | 1, 0, 0 => 10
  | 1, 1, 0 => -10
  | _, _, _ => 0
theorem c43_s0 : allBin (lightOK w_c43 7 t_c43 pv_c43) 4 (2 ^ 4 * 0) = true := by decide +kernel
theorem c43_slices : ∀ j < 1, allBin (lightOK w_c43 7 t_c43 pv_c43) 4 (2 ^ 4 * j) = true
  | 0, _ => c43_s0
  | j + 1, h => absurd h (by omega)
theorem c43_gap : 0 < sumBin (low w_c43.length (fun x => t_c43 (dot pv_c43 x))) w_c43.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_4_1x2 : ¬ Feasible [5, 4, 1, 1] 7 :=
  no_outer w_c43 pv_c43 t_c43 7 rfl
    (fun S hS => all_of_slices _ 4 1 c43_slices S (lt_of_lt_of_eq hS (by decide))) c43_gap

/-! ### Weights [5, 3, 2, 1, 1], degree bound 7 (forced lower bound 10) -/

def w_c44 : List ℕ := [5, 3, 2, 1, 1]
def pv_c44 : List ℕ := [1, 16, 256, 4096, 4096]
def t_c44 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16, acc / 4096 % 16 with
  | 0, 0, 0, 0 => -10
  | 0, 1, 0, 0 => 10
  | 1, 0, 0, 0 => 10
  | 1, 1, 0, 0 => -10
  | _, _, _, _ => 0
theorem c44_s0 : allBin (lightOK w_c44 7 t_c44 pv_c44) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c44_slices : ∀ j < 1, allBin (lightOK w_c44 7 t_c44 pv_c44) 5 (2 ^ 5 * j) = true
  | 0, _ => c44_s0
  | j + 1, h => absurd h (by omega)
theorem c44_gap : 0 < sumBin (low w_c44.length (fun x => t_c44 (dot pv_c44 x))) w_c44.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_3_2_1x2 : ¬ Feasible [5, 3, 2, 1, 1] 7 :=
  no_outer w_c44 pv_c44 t_c44 7 rfl
    (fun S hS => all_of_slices _ 5 1 c44_slices S (lt_of_lt_of_eq hS (by decide))) c44_gap

/-! ### Weights [5, 2, 2, 2, 1, 1], degree bound 7 (forced lower bound 6) -/

def w_c45 : List ℕ := [5, 2, 2, 2, 1, 1]
def pv_c45 : List ℕ := [1, 16, 16, 16, 256, 256]
def t_c45 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 0, 1 => 1
  | 0, 1, 0 => 4
  | 0, 3, 0 => -2
  | 0, 3, 1 => -1
  | 1, 0, 0 => 10
  | 1, 0, 1 => -1
  | 1, 1, 0 => -4
  | 1, 3, 0 => 2
  | 1, 3, 1 => 1
  | _, _, _ => 0
theorem c45_s0 : allBin (lightOK w_c45 7 t_c45 pv_c45) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c45_slices : ∀ j < 1, allBin (lightOK w_c45 7 t_c45 pv_c45) 6 (2 ^ 6 * j) = true
  | 0, _ => c45_s0
  | j + 1, h => absurd h (by omega)
theorem c45_gap : 0 < sumBin (low w_c45.length (fun x => t_c45 (dot pv_c45 x))) w_c45.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_2x3_1x2 : ¬ Feasible [5, 2, 2, 2, 1, 1] 7 :=
  no_outer w_c45 pv_c45 t_c45 7 rfl
    (fun S hS => all_of_slices _ 6 1 c45_slices S (lt_of_lt_of_eq hS (by decide))) c45_gap

/-! ### Weights [4, 3, 3, 1, 1, 1], degree bound 7 (forced lower bound 4) -/

def w_c46 : List ℕ := [4, 3, 3, 1, 1, 1]
def pv_c46 : List ℕ := [1, 16, 16, 256, 256, 256]
def t_c46 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 0, 1 => 2
  | 0, 1, 0 => 6
  | 0, 1, 1 => -1
  | 0, 1, 3 => 1
  | 0, 2, 0 => -2
  | 0, 2, 3 => -2
  | 1, 0, 0 => 8
  | 1, 0, 1 => -1
  | 1, 0, 3 => -1
  | 1, 1, 0 => -4
  | 1, 2, 1 => 1
  | 1, 2, 3 => 1
  | _, _, _ => 0
theorem c46_s0 : allBin (lightOK w_c46 7 t_c46 pv_c46) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c46_slices : ∀ j < 1, allBin (lightOK w_c46 7 t_c46 pv_c46) 6 (2 ^ 6 * j) = true
  | 0, _ => c46_s0
  | j + 1, h => absurd h (by omega)
theorem c46_gap : 0 < sumBin (low w_c46.length (fun x => t_c46 (dot pv_c46 x))) w_c46.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_3x2_1x3 : ¬ Feasible [4, 3, 3, 1, 1, 1] 7 :=
  no_outer w_c46 pv_c46 t_c46 7 rfl
    (fun S hS => all_of_slices _ 6 1 c46_slices S (lt_of_lt_of_eq hS (by decide))) c46_gap

/-! ### Weights [6, 2, 1, 1, 1], degree bound 7 (forced lower bound 10) -/

def w_c47 : List ℕ := [6, 2, 1, 1, 1]
def pv_c47 : List ℕ := [1, 16, 256, 256, 256]
def t_c47 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 10
  | 1, 0, 0 => 10
  | 1, 1, 0 => -10
  | _, _, _ => 0
theorem c47_s0 : allBin (lightOK w_c47 7 t_c47 pv_c47) 5 (2 ^ 5 * 0) = true := by decide +kernel
theorem c47_slices : ∀ j < 1, allBin (lightOK w_c47 7 t_c47 pv_c47) 5 (2 ^ 5 * j) = true
  | 0, _ => c47_s0
  | j + 1, h => absurd h (by omega)
theorem c47_gap : 0 < sumBin (low w_c47.length (fun x => t_c47 (dot pv_c47 x))) w_c47.length 0 := by
  decide +kernel
theorem infeasible_d7_w6_2_1x3 : ¬ Feasible [6, 2, 1, 1, 1] 7 :=
  no_outer w_c47 pv_c47 t_c47 7 rfl
    (fun S hS => all_of_slices _ 5 1 c47_slices S (lt_of_lt_of_eq hS (by decide))) c47_gap

/-! ### Weights [4, 4, 2, 1, 1, 1], degree bound 7 (forced lower bound 10) -/

def w_c48 : List ℕ := [4, 4, 2, 1, 1, 1]
def pv_c48 : List ℕ := [1, 1, 16, 256, 256, 256]
def t_c48 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 1, 0, 0 => 10
  | 2, 0, 0 => -10
  | _, _, _ => 0
theorem c48_s0 : allBin (lightOK w_c48 7 t_c48 pv_c48) 6 (2 ^ 6 * 0) = true := by decide +kernel
theorem c48_slices : ∀ j < 1, allBin (lightOK w_c48 7 t_c48 pv_c48) 6 (2 ^ 6 * j) = true
  | 0, _ => c48_s0
  | j + 1, h => absurd h (by omega)
theorem c48_gap : 0 < sumBin (low w_c48.length (fun x => t_c48 (dot pv_c48 x))) w_c48.length 0 := by
  decide +kernel
theorem infeasible_d7_w4x2_2_1x3 : ¬ Feasible [4, 4, 2, 1, 1, 1] 7 :=
  no_outer w_c48 pv_c48 t_c48 7 rfl
    (fun S hS => all_of_slices _ 6 1 c48_slices S (lt_of_lt_of_eq hS (by decide))) c48_gap

/-! ### Weights [3, 3, 3, 2, 1, 1, 1], degree bound 7 (forced lower bound 6) -/

def w_c49 : List ℕ := [3, 3, 3, 2, 1, 1, 1]
def pv_c49 : List ℕ := [1, 1, 1, 16, 256, 256, 256]
def t_c49 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -9
  | 0, 1, 0 => 6
  | 1, 0, 0 => 6
  | 1, 1, 0 => -3
  | 2, 0, 0 => -3
  | 3, 1, 0 => 3
  | _, _, _ => 0
theorem c49_s0 : allBin (lightOK w_c49 7 t_c49 pv_c49) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c49_slices : ∀ j < 1, allBin (lightOK w_c49 7 t_c49 pv_c49) 7 (2 ^ 7 * j) = true
  | 0, _ => c49_s0
  | j + 1, h => absurd h (by omega)
theorem c49_gap : 0 < sumBin (low w_c49.length (fun x => t_c49 (dot pv_c49 x))) w_c49.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x3_2_1x3 : ¬ Feasible [3, 3, 3, 2, 1, 1, 1] 7 :=
  no_outer w_c49 pv_c49 t_c49 7 rfl
    (fun S hS => all_of_slices _ 7 1 c49_slices S (lt_of_lt_of_eq hS (by decide))) c49_gap

/-! ### Weights [4, 3, 2, 2, 1, 1, 1], degree bound 7 (forced lower bound 5) -/

def w_c50 : List ℕ := [4, 3, 2, 2, 1, 1, 1]
def pv_c50 : List ℕ := [1, 16, 256, 256, 4096, 4096, 4096]
def t_c50 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16, acc / 4096 % 16 with
  | 0, 0, 0, 0 => -10
  | 0, 0, 1, 0 => 5
  | 0, 1, 0, 0 => 5
  | 0, 1, 2, 0 => -5
  | 1, 0, 0, 0 => 10
  | 1, 0, 1, 0 => -5
  | 1, 1, 0, 0 => -5
  | 1, 1, 2, 0 => 5
  | _, _, _, _ => 0
theorem c50_s0 : allBin (lightOK w_c50 7 t_c50 pv_c50) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c50_slices : ∀ j < 1, allBin (lightOK w_c50 7 t_c50 pv_c50) 7 (2 ^ 7 * j) = true
  | 0, _ => c50_s0
  | j + 1, h => absurd h (by omega)
theorem c50_gap : 0 < sumBin (low w_c50.length (fun x => t_c50 (dot pv_c50 x))) w_c50.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_3_2x2_1x3 : ¬ Feasible [4, 3, 2, 2, 1, 1, 1] 7 :=
  no_outer w_c50 pv_c50 t_c50 7 rfl
    (fun S hS => all_of_slices _ 7 1 c50_slices S (lt_of_lt_of_eq hS (by decide))) c50_gap

/-! ### Weights [3, 3, 2, 2, 2, 1, 1, 1], degree bound 7 (forced lower bound 6) -/

def w_c51 : List ℕ := [3, 3, 2, 2, 2, 1, 1, 1]
def pv_c51 : List ℕ := [1, 1, 16, 16, 16, 256, 256, 256]
def t_c51 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -27
  | 0, 0, 1 => 2
  | 0, 1, 0 => 12
  | 0, 1, 1 => -1
  | 0, 2, 0 => -3
  | 0, 3, 1 => 1
  | 1, 0, 0 => 18
  | 1, 1, 0 => -6
  | 2, 0, 0 => -9
  | 2, 0, 1 => -2
  | 2, 1, 1 => 1
  | 2, 2, 0 => 3
  | 2, 3, 1 => -1
  | _, _, _ => 0
theorem c51_s0 : allBin (lightOK w_c51 7 t_c51 pv_c51) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c51_slices : ∀ j < 1, allBin (lightOK w_c51 7 t_c51 pv_c51) 8 (2 ^ 8 * j) = true
  | 0, _ => c51_s0
  | j + 1, h => absurd h (by omega)
theorem c51_gap : 0 < sumBin (low w_c51.length (fun x => t_c51 (dot pv_c51 x))) w_c51.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x2_2x3_1x3 : ¬ Feasible [3, 3, 2, 2, 2, 1, 1, 1] 7 :=
  no_outer w_c51 pv_c51 t_c51 7 rfl
    (fun S hS => all_of_slices _ 8 1 c51_slices S (lt_of_lt_of_eq hS (by decide))) c51_gap

/-! ### Weights [4, 2, 2, 2, 2, 1, 1, 1], degree bound 7 (forced lower bound 6) -/

def w_c52 : List ℕ := [4, 2, 2, 2, 2, 1, 1, 1]
def pv_c52 : List ℕ := [1, 16, 16, 16, 16, 256, 256, 256]
def t_c52 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -9
  | 0, 1, 0 => 3
  | 0, 4, 0 => -3
  | 1, 0, 0 => 9
  | 1, 1, 0 => -3
  | 1, 4, 0 => 3
  | _, _, _ => 0
theorem c52_s0 : allBin (lightOK w_c52 7 t_c52 pv_c52) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c52_slices : ∀ j < 1, allBin (lightOK w_c52 7 t_c52 pv_c52) 8 (2 ^ 8 * j) = true
  | 0, _ => c52_s0
  | j + 1, h => absurd h (by omega)
theorem c52_gap : 0 < sumBin (low w_c52.length (fun x => t_c52 (dot pv_c52 x))) w_c52.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_2x4_1x3 : ¬ Feasible [4, 2, 2, 2, 2, 1, 1, 1] 7 :=
  no_outer w_c52 pv_c52 t_c52 7 rfl
    (fun S hS => all_of_slices _ 8 1 c52_slices S (lt_of_lt_of_eq hS (by decide))) c52_gap

/-! ### Weights [3, 2, 2, 2, 2, 2, 1, 1, 1], degree bound 7 (forced lower bound 14) -/

def w_c53 : List ℕ := [3, 2, 2, 2, 2, 2, 1, 1, 1]
def pv_c53 : List ℕ := [1, 16, 16, 16, 16, 16, 256, 256, 256]
def t_c53 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -100
  | 0, 0, 1 => 12
  | 0, 0, 3 => 1
  | 0, 1, 0 => 40
  | 0, 1, 1 => -3
  | 0, 2, 0 => -10
  | 0, 4, 3 => -1
  | 0, 5, 1 => 3
  | 0, 5, 3 => 4
  | 1, 0, 0 => 58
  | 1, 0, 1 => -4
  | 1, 0, 3 => -7
  | 1, 1, 0 => -16
  | 1, 1, 3 => 2
  | 1, 3, 1 => 1
  | 1, 4, 0 => 6
  | 1, 4, 3 => -1
  | 1, 5, 0 => -8
  | 1, 5, 1 => -6
  | 1, 5, 3 => 2
  | _, _, _ => 0
theorem c53_s0 : allBin (lightOK w_c53 7 t_c53 pv_c53) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c53_s1 : allBin (lightOK w_c53 7 t_c53 pv_c53) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c53_slices : ∀ j < 2, allBin (lightOK w_c53 7 t_c53 pv_c53) 8 (2 ^ 8 * j) = true
  | 0, _ => c53_s0
  | 1, _ => c53_s1
  | j + 2, h => absurd h (by omega)
theorem c53_gap : 0 < sumBin (low w_c53.length (fun x => t_c53 (dot pv_c53 x))) w_c53.length 0 := by
  decide +kernel
theorem infeasible_d7_w3_2x5_1x3 : ¬ Feasible [3, 2, 2, 2, 2, 2, 1, 1, 1] 7 :=
  no_outer w_c53 pv_c53 t_c53 7 rfl
    (fun S hS => all_of_slices _ 8 2 c53_slices S (lt_of_lt_of_eq hS (by decide))) c53_gap

/-! ### Weights [2, 2, 2, 2, 2, 2, 2, 1, 1, 1], degree bound 7 (forced lower bound 3) -/

def w_c54 : List ℕ := [2, 2, 2, 2, 2, 2, 2, 1, 1, 1]
def pv_c54 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 16, 16, 16]
def t_c54 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 1, 0 => 4
  | 2, 0 => -1
  | 6, 0 => 1
  | 7, 0 => -4
  | _, _ => 0
theorem c54_s0 : allBin (lightOK w_c54 7 t_c54 pv_c54) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c54_s1 : allBin (lightOK w_c54 7 t_c54 pv_c54) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c54_s2 : allBin (lightOK w_c54 7 t_c54 pv_c54) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c54_s3 : allBin (lightOK w_c54 7 t_c54 pv_c54) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c54_slices : ∀ j < 4, allBin (lightOK w_c54 7 t_c54 pv_c54) 8 (2 ^ 8 * j) = true
  | 0, _ => c54_s0
  | 1, _ => c54_s1
  | 2, _ => c54_s2
  | 3, _ => c54_s3
  | j + 4, h => absurd h (by omega)
theorem c54_gap : 0 < sumBin (low w_c54.length (fun x => t_c54 (dot pv_c54 x))) w_c54.length 0 := by
  decide +kernel
theorem infeasible_d7_w2x7_1x3 : ¬ Feasible [2, 2, 2, 2, 2, 2, 2, 1, 1, 1] 7 :=
  no_outer w_c54 pv_c54 t_c54 7 rfl
    (fun S hS => all_of_slices _ 8 4 c54_slices S (lt_of_lt_of_eq hS (by decide))) c54_gap

/-! ### Weights [5, 3, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 10) -/

def w_c55 : List ℕ := [5, 3, 1, 1, 1, 1, 1]
def pv_c55 : List ℕ := [1, 16, 256, 256, 256, 256, 256]
def t_c55 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 10
  | 1, 0, 0 => 10
  | 1, 1, 0 => -10
  | _, _, _ => 0
theorem c55_s0 : allBin (lightOK w_c55 7 t_c55 pv_c55) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c55_slices : ∀ j < 1, allBin (lightOK w_c55 7 t_c55 pv_c55) 7 (2 ^ 7 * j) = true
  | 0, _ => c55_s0
  | j + 1, h => absurd h (by omega)
theorem c55_gap : 0 < sumBin (low w_c55.length (fun x => t_c55 (dot pv_c55 x))) w_c55.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_3_1x5 : ¬ Feasible [5, 3, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c55 pv_c55 t_c55 7 rfl
    (fun S hS => all_of_slices _ 7 1 c55_slices S (lt_of_lt_of_eq hS (by decide))) c55_gap

/-! ### Weights [5, 2, 2, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 5) -/

def w_c56 : List ℕ := [5, 2, 2, 1, 1, 1, 1, 1]
def pv_c56 : List ℕ := [1, 16, 16, 256, 256, 256, 256, 256]
def t_c56 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 0, 1 => 1
  | 0, 1, 0 => 5
  | 0, 2, 1 => -1
  | 1, 0, 0 => 10
  | 1, 0, 1 => -1
  | 1, 1, 0 => -5
  | 1, 2, 1 => 1
  | _, _, _ => 0
theorem c56_s0 : allBin (lightOK w_c56 7 t_c56 pv_c56) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c56_slices : ∀ j < 1, allBin (lightOK w_c56 7 t_c56 pv_c56) 8 (2 ^ 8 * j) = true
  | 0, _ => c56_s0
  | j + 1, h => absurd h (by omega)
theorem c56_gap : 0 < sumBin (low w_c56.length (fun x => t_c56 (dot pv_c56 x))) w_c56.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_2x2_1x5 : ¬ Feasible [5, 2, 2, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c56 pv_c56 t_c56 7 rfl
    (fun S hS => all_of_slices _ 8 1 c56_slices S (lt_of_lt_of_eq hS (by decide))) c56_gap

/-! ### Weights [6, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 8) -/

def w_c57 : List ℕ := [6, 1, 1, 1, 1, 1, 1]
def pv_c57 : List ℕ := [1, 16, 16, 16, 16, 16, 16]
def t_c57 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 2
  | 0, 6 => -2
  | 1, 0 => 10
  | 1, 1 => -2
  | 1, 6 => 2
  | _, _ => 0
theorem c57_s0 : allBin (lightOK w_c57 7 t_c57 pv_c57) 7 (2 ^ 7 * 0) = true := by decide +kernel
theorem c57_slices : ∀ j < 1, allBin (lightOK w_c57 7 t_c57 pv_c57) 7 (2 ^ 7 * j) = true
  | 0, _ => c57_s0
  | j + 1, h => absurd h (by omega)
theorem c57_gap : 0 < sumBin (low w_c57.length (fun x => t_c57 (dot pv_c57 x))) w_c57.length 0 := by
  decide +kernel
theorem infeasible_d7_w6_1x6 : ¬ Feasible [6, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c57 pv_c57 t_c57 7 rfl
    (fun S hS => all_of_slices _ 7 1 c57_slices S (lt_of_lt_of_eq hS (by decide))) c57_gap

/-! ### Weights [4, 4, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 10) -/

def w_c58 : List ℕ := [4, 4, 1, 1, 1, 1, 1, 1]
def pv_c58 : List ℕ := [1, 1, 16, 16, 16, 16, 16, 16]
def t_c58 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 1, 0 => 10
  | 2, 0 => -10
  | _, _ => 0
theorem c58_s0 : allBin (lightOK w_c58 7 t_c58 pv_c58) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c58_slices : ∀ j < 1, allBin (lightOK w_c58 7 t_c58 pv_c58) 8 (2 ^ 8 * j) = true
  | 0, _ => c58_s0
  | j + 1, h => absurd h (by omega)
theorem c58_gap : 0 < sumBin (low w_c58.length (fun x => t_c58 (dot pv_c58 x))) w_c58.length 0 := by
  decide +kernel
theorem infeasible_d7_w4x2_1x6 : ¬ Feasible [4, 4, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c58 pv_c58 t_c58 7 rfl
    (fun S hS => all_of_slices _ 8 1 c58_slices S (lt_of_lt_of_eq hS (by decide))) c58_gap

/-! ### Weights [3, 3, 3, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 1) -/

def w_c59 : List ℕ := [3, 3, 3, 1, 1, 1, 1, 1, 1]
def pv_c59 : List ℕ := [1, 1, 1, 16, 16, 16, 16, 16, 16]
def t_c59 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -10
  | 0, 1 => 2
  | 0, 6 => -2
  | 1, 0 => 5
  | 1, 1 => -1
  | 1, 6 => 1
  | 3, 0 => -5
  | 3, 1 => 1
  | 3, 6 => -1
  | _, _ => 0
theorem c59_s0 : allBin (lightOK w_c59 7 t_c59 pv_c59) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c59_s1 : allBin (lightOK w_c59 7 t_c59 pv_c59) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c59_slices : ∀ j < 2, allBin (lightOK w_c59 7 t_c59 pv_c59) 8 (2 ^ 8 * j) = true
  | 0, _ => c59_s0
  | 1, _ => c59_s1
  | j + 2, h => absurd h (by omega)
theorem c59_gap : 0 < sumBin (low w_c59.length (fun x => t_c59 (dot pv_c59 x))) w_c59.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x3_1x6 : ¬ Feasible [3, 3, 3, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c59 pv_c59 t_c59 7 rfl
    (fun S hS => all_of_slices _ 8 2 c59_slices S (lt_of_lt_of_eq hS (by decide))) c59_gap

/-! ### Weights [4, 3, 2, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 2) -/

def w_c60 : List ℕ := [4, 3, 2, 1, 1, 1, 1, 1, 1]
def pv_c60 : List ℕ := [1, 16, 256, 4096, 4096, 4096, 4096, 4096, 4096]
def t_c60 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16, acc / 4096 % 16 with
  | 0, 0, 0, 0 => -10
  | 0, 0, 0, 1 => 1
  | 0, 0, 0, 6 => -1
  | 0, 0, 1, 0 => 5
  | 0, 1, 0, 0 => 5
  | 0, 1, 1, 1 => -1
  | 0, 1, 1, 6 => 1
  | 1, 0, 0, 0 => 10
  | 1, 0, 0, 1 => -1
  | 1, 0, 0, 6 => 1
  | 1, 0, 1, 0 => -5
  | 1, 1, 0, 0 => -5
  | 1, 1, 1, 1 => 1
  | 1, 1, 1, 6 => -1
  | _, _, _, _ => 0
theorem c60_s0 : allBin (lightOK w_c60 7 t_c60 pv_c60) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c60_s1 : allBin (lightOK w_c60 7 t_c60 pv_c60) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c60_slices : ∀ j < 2, allBin (lightOK w_c60 7 t_c60 pv_c60) 8 (2 ^ 8 * j) = true
  | 0, _ => c60_s0
  | 1, _ => c60_s1
  | j + 2, h => absurd h (by omega)
theorem c60_gap : 0 < sumBin (low w_c60.length (fun x => t_c60 (dot pv_c60 x))) w_c60.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_3_2_1x6 : ¬ Feasible [4, 3, 2, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c60 pv_c60 t_c60 7 rfl
    (fun S hS => all_of_slices _ 8 2 c60_slices S (lt_of_lt_of_eq hS (by decide))) c60_gap

/-! ### Weights [3, 3, 2, 2, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 6) -/

def w_c61 : List ℕ := [3, 3, 2, 2, 1, 1, 1, 1, 1, 1]
def pv_c61 : List ℕ := [1, 1, 16, 16, 256, 256, 256, 256, 256, 256]
def t_c61 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -99
  | 0, 0, 1 => 13
  | 0, 0, 4 => -1
  | 0, 1, 0 => 36
  | 0, 1, 1 => -3
  | 0, 2, 0 => -3
  | 0, 2, 1 => -1
  | 0, 2, 4 => 1
  | 0, 2, 6 => -6
  | 1, 0, 0 => 66
  | 1, 0, 1 => -6
  | 1, 0, 6 => 6
  | 1, 1, 0 => -18
  | 2, 0, 0 => -33
  | 2, 0, 1 => -1
  | 2, 0, 4 => 1
  | 2, 0, 6 => -12
  | 2, 1, 1 => 3
  | 2, 2, 0 => 3
  | 2, 2, 1 => 1
  | 2, 2, 4 => -1
  | 2, 2, 6 => 6
  | _, _, _ => 0
theorem c61_s0 : allBin (lightOK w_c61 7 t_c61 pv_c61) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c61_s1 : allBin (lightOK w_c61 7 t_c61 pv_c61) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c61_s2 : allBin (lightOK w_c61 7 t_c61 pv_c61) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c61_s3 : allBin (lightOK w_c61 7 t_c61 pv_c61) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c61_slices : ∀ j < 4, allBin (lightOK w_c61 7 t_c61 pv_c61) 8 (2 ^ 8 * j) = true
  | 0, _ => c61_s0
  | 1, _ => c61_s1
  | 2, _ => c61_s2
  | 3, _ => c61_s3
  | j + 4, h => absurd h (by omega)
theorem c61_gap : 0 < sumBin (low w_c61.length (fun x => t_c61 (dot pv_c61 x))) w_c61.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x2_2x2_1x6 : ¬ Feasible [3, 3, 2, 2, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c61 pv_c61 t_c61 7 rfl
    (fun S hS => all_of_slices _ 8 4 c61_slices S (lt_of_lt_of_eq hS (by decide))) c61_gap

/-! ### Weights [4, 2, 2, 2, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 5) -/

def w_c62 : List ℕ := [4, 2, 2, 2, 1, 1, 1, 1, 1, 1]
def pv_c62 : List ℕ := [1, 16, 16, 16, 256, 256, 256, 256, 256, 256]
def t_c62 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -10
  | 0, 1, 0 => 5
  | 0, 3, 0 => -5
  | 1, 0, 0 => 10
  | 1, 1, 0 => -5
  | 1, 3, 0 => 5
  | _, _, _ => 0
theorem c62_s0 : allBin (lightOK w_c62 7 t_c62 pv_c62) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c62_s1 : allBin (lightOK w_c62 7 t_c62 pv_c62) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c62_s2 : allBin (lightOK w_c62 7 t_c62 pv_c62) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c62_s3 : allBin (lightOK w_c62 7 t_c62 pv_c62) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c62_slices : ∀ j < 4, allBin (lightOK w_c62 7 t_c62 pv_c62) 8 (2 ^ 8 * j) = true
  | 0, _ => c62_s0
  | 1, _ => c62_s1
  | 2, _ => c62_s2
  | 3, _ => c62_s3
  | j + 4, h => absurd h (by omega)
theorem c62_gap : 0 < sumBin (low w_c62.length (fun x => t_c62 (dot pv_c62 x))) w_c62.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_2x3_1x6 : ¬ Feasible [4, 2, 2, 2, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c62 pv_c62 t_c62 7 rfl
    (fun S hS => all_of_slices _ 8 4 c62_slices S (lt_of_lt_of_eq hS (by decide))) c62_gap

/-! ### Weights [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 8) -/

def w_c63 : List ℕ := [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]
def pv_c63 : List ℕ := [1, 16, 16, 16, 16, 256, 256, 256, 256, 256, 256]
def t_c63 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -299
  | 0, 0, 1 => 41
  | 0, 0, 2 => -3
  | 0, 0, 6 => 2
  | 0, 1, 0 => 111
  | 0, 1, 1 => -9
  | 0, 1, 6 => 3
  | 0, 2, 0 => -24
  | 0, 3, 5 => -2
  | 0, 4, 0 => -8
  | 0, 4, 3 => 1
  | 0, 4, 4 => 1
  | 0, 4, 5 => 5
  | 0, 4, 6 => -9
  | 1, 0, 0 => 193
  | 1, 0, 1 => -17
  | 1, 0, 5 => 2
  | 1, 0, 6 => -15
  | 1, 1, 0 => -52
  | 1, 2, 2 => 1
  | 1, 2, 6 => 1
  | 1, 3, 0 => 1
  | 1, 3, 1 => 3
  | 1, 3, 6 => 1
  | 1, 4, 0 => 18
  | 1, 4, 2 => -3
  | 1, 4, 3 => -1
  | 1, 4, 4 => -1
  | 1, 4, 5 => 1
  | _, _, _ => 0
theorem c63_s0 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c63_s1 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c63_s2 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c63_s3 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c63_s4 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c63_s5 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c63_s6 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c63_s7 : allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c63_slices : ∀ j < 8, allBin (lightOK w_c63 7 t_c63 pv_c63) 8 (2 ^ 8 * j) = true
  | 0, _ => c63_s0
  | 1, _ => c63_s1
  | 2, _ => c63_s2
  | 3, _ => c63_s3
  | 4, _ => c63_s4
  | 5, _ => c63_s5
  | 6, _ => c63_s6
  | 7, _ => c63_s7
  | j + 8, h => absurd h (by omega)
theorem c63_gap : 0 < sumBin (low w_c63.length (fun x => t_c63 (dot pv_c63 x))) w_c63.length 0 := by
  decide +kernel
theorem infeasible_d7_w3_2x4_1x6 : ¬ Feasible [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c63 pv_c63 t_c63 7 rfl
    (fun S hS => all_of_slices _ 8 8 c63_slices S (lt_of_lt_of_eq hS (by decide))) c63_gap

/-! ### Weights [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 4) -/

def w_c64 : List ℕ := [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]
def pv_c64 : List ℕ := [1, 1, 1, 1, 1, 1, 16, 16, 16, 16, 16, 16]
def t_c64 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -77
  | 0, 1 => 4
  | 0, 6 => -4
  | 1, 0 => 34
  | 1, 1 => -1
  | 1, 6 => 1
  | 2, 0 => -10
  | 4, 0 => 1
  | 5, 0 => 2
  | 5, 1 => 1
  | 5, 6 => -1
  | 6, 0 => -4
  | 6, 1 => -4
  | 6, 6 => 4
  | _, _ => 0
theorem c64_s0 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c64_s1 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c64_s2 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c64_s3 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c64_s4 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c64_s5 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c64_s6 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c64_s7 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c64_s8 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 8) = true := by decide +kernel
theorem c64_s9 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 9) = true := by decide +kernel
theorem c64_s10 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 10) = true := by decide +kernel
theorem c64_s11 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 11) = true := by decide +kernel
theorem c64_s12 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 12) = true := by decide +kernel
theorem c64_s13 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 13) = true := by decide +kernel
theorem c64_s14 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 14) = true := by decide +kernel
theorem c64_s15 : allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * 15) = true := by decide +kernel
theorem c64_slices : ∀ j < 16, allBin (lightOK w_c64 7 t_c64 pv_c64) 8 (2 ^ 8 * j) = true
  | 0, _ => c64_s0
  | 1, _ => c64_s1
  | 2, _ => c64_s2
  | 3, _ => c64_s3
  | 4, _ => c64_s4
  | 5, _ => c64_s5
  | 6, _ => c64_s6
  | 7, _ => c64_s7
  | 8, _ => c64_s8
  | 9, _ => c64_s9
  | 10, _ => c64_s10
  | 11, _ => c64_s11
  | 12, _ => c64_s12
  | 13, _ => c64_s13
  | 14, _ => c64_s14
  | 15, _ => c64_s15
  | j + 16, h => absurd h (by omega)
theorem c64_gap : 0 < sumBin (low w_c64.length (fun x => t_c64 (dot pv_c64 x))) w_c64.length 0 := by
  decide +kernel
theorem infeasible_d7_w2x6_1x6 : ¬ Feasible [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c64 pv_c64 t_c64 7 rfl
    (fun S hS => all_of_slices _ 8 16 c64_slices S (lt_of_lt_of_eq hS (by decide))) c64_gap

/-! ### Weights [5, 2, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 40) -/

def w_c65 : List ℕ := [5, 2, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c65 : List ℕ := [1, 16, 256, 256, 256, 256, 256, 256, 256, 256]
def t_c65 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -98
  | 0, 0, 1 => 12
  | 0, 0, 8 => 2
  | 0, 1, 0 => 56
  | 0, 1, 2 => -2
  | 1, 0, 0 => 98
  | 1, 0, 1 => -12
  | 1, 0, 8 => -2
  | 1, 1, 0 => -56
  | 1, 1, 2 => 2
  | _, _, _ => 0
theorem c65_s0 : allBin (lightOK w_c65 7 t_c65 pv_c65) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c65_s1 : allBin (lightOK w_c65 7 t_c65 pv_c65) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c65_s2 : allBin (lightOK w_c65 7 t_c65 pv_c65) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c65_s3 : allBin (lightOK w_c65 7 t_c65 pv_c65) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c65_slices : ∀ j < 4, allBin (lightOK w_c65 7 t_c65 pv_c65) 8 (2 ^ 8 * j) = true
  | 0, _ => c65_s0
  | 1, _ => c65_s1
  | 2, _ => c65_s2
  | 3, _ => c65_s3
  | j + 4, h => absurd h (by omega)
theorem c65_gap : 0 < sumBin (low w_c65.length (fun x => t_c65 (dot pv_c65 x))) w_c65.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_2_1x8 : ¬ Feasible [5, 2, 1, 1, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c65 pv_c65 t_c65 7 rfl
    (fun S hS => all_of_slices _ 8 4 c65_slices S (lt_of_lt_of_eq hS (by decide))) c65_gap

/-! ### Weights [4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 12) -/

def w_c66 : List ℕ := [4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c66 : List ℕ := [1, 16, 256, 256, 256, 256, 256, 256, 256, 256, 256]
def t_c66 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -63
  | 0, 0, 1 => 6
  | 0, 0, 8 => 1
  | 0, 1, 0 => 42
  | 0, 1, 2 => -1
  | 0, 1, 9 => -6
  | 1, 0, 0 => 63
  | 1, 0, 1 => -6
  | 1, 0, 8 => -1
  | 1, 1, 0 => -42
  | 1, 1, 2 => 1
  | 1, 1, 9 => 6
  | _, _, _ => 0
theorem c66_s0 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c66_s1 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c66_s2 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c66_s3 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c66_s4 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c66_s5 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c66_s6 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c66_s7 : allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c66_slices : ∀ j < 8, allBin (lightOK w_c66 7 t_c66 pv_c66) 8 (2 ^ 8 * j) = true
  | 0, _ => c66_s0
  | 1, _ => c66_s1
  | 2, _ => c66_s2
  | 3, _ => c66_s3
  | 4, _ => c66_s4
  | 5, _ => c66_s5
  | 6, _ => c66_s6
  | 7, _ => c66_s7
  | j + 8, h => absurd h (by omega)
theorem c66_gap : 0 < sumBin (low w_c66.length (fun x => t_c66 (dot pv_c66 x))) w_c66.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_3_1x9 : ¬ Feasible [4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c66 pv_c66 t_c66 7 rfl
    (fun S hS => all_of_slices _ 8 8 c66_slices S (lt_of_lt_of_eq hS (by decide))) c66_gap

/-! ### Weights [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 116) -/

def w_c67 : List ℕ := [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c67 : List ℕ := [1, 1, 16, 256, 256, 256, 256, 256, 256, 256, 256, 256]
def t_c67 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -952
  | 0, 0, 1 => 112
  | 0, 0, 2 => -5
  | 0, 0, 6 => -1
  | 0, 1, 0 => 448
  | 0, 1, 1 => -35
  | 0, 1, 5 => 1
  | 0, 1, 9 => -51
  | 1, 0, 0 => 672
  | 1, 0, 1 => -56
  | 1, 0, 9 => 40
  | 1, 1, 0 => -224
  | 1, 1, 9 => 16
  | 2, 0, 0 => -392
  | 2, 0, 2 => 5
  | 2, 0, 6 => 1
  | 2, 0, 9 => -80
  | 2, 1, 1 => 35
  | 2, 1, 5 => -1
  | 2, 1, 9 => 19
  | _, _, _ => 0
theorem c67_s0 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c67_s1 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c67_s2 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c67_s3 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c67_s4 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c67_s5 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c67_s6 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c67_s7 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c67_s8 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 8) = true := by decide +kernel
theorem c67_s9 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 9) = true := by decide +kernel
theorem c67_s10 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 10) = true := by decide +kernel
theorem c67_s11 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 11) = true := by decide +kernel
theorem c67_s12 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 12) = true := by decide +kernel
theorem c67_s13 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 13) = true := by decide +kernel
theorem c67_s14 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 14) = true := by decide +kernel
theorem c67_s15 : allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * 15) = true := by decide +kernel
theorem c67_slices : ∀ j < 16, allBin (lightOK w_c67 7 t_c67 pv_c67) 8 (2 ^ 8 * j) = true
  | 0, _ => c67_s0
  | 1, _ => c67_s1
  | 2, _ => c67_s2
  | 3, _ => c67_s3
  | 4, _ => c67_s4
  | 5, _ => c67_s5
  | 6, _ => c67_s6
  | 7, _ => c67_s7
  | 8, _ => c67_s8
  | 9, _ => c67_s9
  | 10, _ => c67_s10
  | 11, _ => c67_s11
  | 12, _ => c67_s12
  | 13, _ => c67_s13
  | 14, _ => c67_s14
  | 15, _ => c67_s15
  | j + 16, h => absurd h (by omega)
theorem c67_gap : 0 < sumBin (low w_c67.length (fun x => t_c67 (dot pv_c67 x))) w_c67.length 0 := by
  decide +kernel
theorem infeasible_d7_w3x2_2_1x9 : ¬ Feasible [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c67 pv_c67 t_c67 7 rfl
    (fun S hS => all_of_slices _ 8 16 c67_slices S (lt_of_lt_of_eq hS (by decide))) c67_gap

/-! ### Weights [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 6) -/

def w_c68 : List ℕ := [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c68 : List ℕ := [1, 16, 16, 256, 256, 256, 256, 256, 256, 256, 256, 256]
def t_c68 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16, acc / 256 % 16 with
  | 0, 0, 0 => -30
  | 0, 0, 1 => 2
  | 0, 0, 9 => -2
  | 0, 1, 0 => 14
  | 0, 2, 0 => 2
  | 0, 2, 1 => -2
  | 0, 2, 9 => 2
  | 1, 0, 0 => 30
  | 1, 0, 1 => -2
  | 1, 0, 9 => 2
  | 1, 1, 0 => -14
  | 1, 2, 0 => -2
  | 1, 2, 1 => 2
  | 1, 2, 9 => -2
  | _, _, _ => 0
theorem c68_s0 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c68_s1 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c68_s2 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c68_s3 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c68_s4 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c68_s5 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c68_s6 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c68_s7 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c68_s8 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 8) = true := by decide +kernel
theorem c68_s9 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 9) = true := by decide +kernel
theorem c68_s10 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 10) = true := by decide +kernel
theorem c68_s11 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 11) = true := by decide +kernel
theorem c68_s12 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 12) = true := by decide +kernel
theorem c68_s13 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 13) = true := by decide +kernel
theorem c68_s14 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 14) = true := by decide +kernel
theorem c68_s15 : allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * 15) = true := by decide +kernel
theorem c68_slices : ∀ j < 16, allBin (lightOK w_c68 7 t_c68 pv_c68) 8 (2 ^ 8 * j) = true
  | 0, _ => c68_s0
  | 1, _ => c68_s1
  | 2, _ => c68_s2
  | 3, _ => c68_s3
  | 4, _ => c68_s4
  | 5, _ => c68_s5
  | 6, _ => c68_s6
  | 7, _ => c68_s7
  | 8, _ => c68_s8
  | 9, _ => c68_s9
  | 10, _ => c68_s10
  | 11, _ => c68_s11
  | 12, _ => c68_s12
  | 13, _ => c68_s13
  | 14, _ => c68_s14
  | 15, _ => c68_s15
  | j + 16, h => absurd h (by omega)
theorem c68_gap : 0 < sumBin (low w_c68.length (fun x => t_c68 (dot pv_c68 x))) w_c68.length 0 := by
  decide +kernel
theorem infeasible_d7_w4_2x2_1x9 : ¬ Feasible [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c68 pv_c68 t_c68 7 rfl
    (fun S hS => all_of_slices _ 8 16 c68_slices S (lt_of_lt_of_eq hS (by decide))) c68_gap

/-! ### Weights [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 7 (forced lower bound 66) -/

def w_c71 : List ℕ := [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_c71 : List ℕ := [1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
def t_c71 (acc : ℕ) : ℤ :=
  match acc % 16, acc / 16 % 16 with
  | 0, 0 => -240
  | 0, 1 => 36
  | 0, 3 => -1
  | 0, 11 => 9
  | 1, 0 => 240
  | 1, 1 => -36
  | 1, 3 => 1
  | 1, 11 => -9
  | _, _ => 0
theorem c71_s0 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 0) = true := by decide +kernel
theorem c71_s1 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 1) = true := by decide +kernel
theorem c71_s2 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 2) = true := by decide +kernel
theorem c71_s3 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 3) = true := by decide +kernel
theorem c71_s4 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 4) = true := by decide +kernel
theorem c71_s5 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 5) = true := by decide +kernel
theorem c71_s6 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 6) = true := by decide +kernel
theorem c71_s7 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 7) = true := by decide +kernel
theorem c71_s8 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 8) = true := by decide +kernel
theorem c71_s9 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 9) = true := by decide +kernel
theorem c71_s10 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 10) = true := by decide +kernel
theorem c71_s11 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 11) = true := by decide +kernel
theorem c71_s12 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 12) = true := by decide +kernel
theorem c71_s13 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 13) = true := by decide +kernel
theorem c71_s14 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 14) = true := by decide +kernel
theorem c71_s15 : allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * 15) = true := by decide +kernel
theorem c71_slices : ∀ j < 16, allBin (lightOK w_c71 7 t_c71 pv_c71) 8 (2 ^ 8 * j) = true
  | 0, _ => c71_s0
  | 1, _ => c71_s1
  | 2, _ => c71_s2
  | 3, _ => c71_s3
  | 4, _ => c71_s4
  | 5, _ => c71_s5
  | 6, _ => c71_s6
  | 7, _ => c71_s7
  | 8, _ => c71_s8
  | 9, _ => c71_s9
  | 10, _ => c71_s10
  | 11, _ => c71_s11
  | 12, _ => c71_s12
  | 13, _ => c71_s13
  | 14, _ => c71_s14
  | 15, _ => c71_s15
  | j + 16, h => absurd h (by omega)
theorem c71_gap : 0 < sumBin (low w_c71.length (fun x => t_c71 (dot pv_c71 x))) w_c71.length 0 := by
  decide +kernel
theorem infeasible_d7_w5_1x11 : ¬ Feasible [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 7 :=
  no_outer w_c71 pv_c71 t_c71 7 rfl
    (fun S hS => all_of_slices _ 8 16 c71_slices S (lt_of_lt_of_eq hS (by decide))) c71_gap

/-! ### Weights [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], degree bound 6: a chain of 6 certificates

Variable classes: 1 of weight 2, 2 of weight 2, 10 of weight 1.  The type of an input is the mixed-radix number
`1·a0 + 2·a1 + 6·a2` (`a_c` = how many variables of class `c` are set), below 66. -/

def w_r : List ℕ := [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def pv_r : List ℕ := [1, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
/-- Number of inputs of each type. -/
def sizes_r (τ : ℕ) : ℤ :=
  ([1, 1, 2, 2, 1, 1, 10, 10, 20, 20, 10, 10, 45, 45, 90, 90, 45, 45, 120, 120, 240, 240, 120, 120, 210, 210, 420, 420, 210, 210, 252, 252, 504, 504, 252, 252, 210, 210, 420, 420, 210, 210, 120, 120, 240, 240, 120, 120, 45, 45, 90, 90, 45, 45, 10, 10, 20, 20, 10, 10, 1, 1, 2, 2, 1, 1] : List ℤ).getD τ 0
theorem r_sizes : allBin (fun τ => decide
    (supSum (fun a => if a = τ then (1 : ℤ) else 0) pv_r 0 0 = sizes_r τ)) 7 0 = true := by
  decide +kernel
/-- Only the origin has type 0, and only unit vectors have the unit types. -/
theorem r_units : allBin (fun x => decide ((dot pv_r x = 0 → x = 0) ∧
    (dot pv_r x = 1 ∨ dot pv_r x = 2 ∨ dot pv_r x = 6 → ∃ i < 13, x = 2 ^ i))) 13 0 = true := by
  decide +kernel

def t_r0 (acc : ℕ) : ℤ :=
  if acc < 66 then
    match acc % 2, acc / 2 % 3, acc / 6 with
    | 0, 0, 0 => -798
    | 1, 0, 0 => 330
    | 0, 1, 0 => 490
    | 1, 1, 0 => -134
    | 0, 2, 0 => -294
    | 1, 2, 0 => 15
    | 0, 0, 1 => 137
    | 1, 0, 1 => -33
    | 0, 1, 1 => -60
    | 1, 1, 1 => -2
    | 0, 2, 1 => 25
    | 1, 2, 1 => 15
    | 0, 0, 2 => -13
    | 1, 1, 2 => 1
    | 0, 2, 2 => 1
    | 0, 1, 3 => 1
    | 1, 1, 3 => 1
    | 1, 2, 4 => -1
    | 1, 2, 8 => 1
    | 0, 1, 9 => -1
    | 1, 1, 9 => -1
    | 0, 0, 10 => 13
    | 1, 1, 10 => -1
    | 0, 2, 10 => -1
    | _, _, _ => 0
  else 0
theorem t_r0_zero : ∀ a, 66 ≤ a → t_r0 a = 0 := by
  intro a h
  unfold t_r0
  rw [if_neg (by omega)]
theorem r0_s0 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 0) = true := by decide +kernel
theorem r0_s1 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 1) = true := by decide +kernel
theorem r0_s2 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 2) = true := by decide +kernel
theorem r0_s3 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 3) = true := by decide +kernel
theorem r0_s4 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 4) = true := by decide +kernel
theorem r0_s5 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 5) = true := by decide +kernel
theorem r0_s6 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 6) = true := by decide +kernel
theorem r0_s7 : allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * 7) = true := by decide +kernel
theorem r0_slices : ∀ j < 8, allBin (lightOK w_r 6 t_r0 pv_r) 10 (2 ^ 10 * j) = true
  | 0, _ => r0_s0
  | 1, _ => r0_s1
  | 2, _ => r0_s2
  | 3, _ => r0_s3
  | 4, _ => r0_s4
  | 5, _ => r0_s5
  | 6, _ => r0_s6
  | 7, _ => r0_s7
  | j + 8, h => absurd h (by omega)

def t_r1 (acc : ℕ) : ℤ :=
  if acc < 66 then
    match acc % 2, acc / 2 % 3, acc / 6 with
    | 0, 0, 0 => -27820
    | 1, 0, 0 => 13748
    | 0, 1, 0 => 15414
    | 1, 1, 0 => -5564
    | 0, 2, 0 => -7760
    | 1, 2, 0 => 696
    | 0, 0, 1 => 4328
    | 1, 0, 1 => -1318
    | 0, 1, 1 => -1556
    | 0, 2, 1 => 364
    | 1, 2, 1 => 522
    | 0, 0, 2 => -357
    | 1, 1, 3 => 41
    | 0, 2, 3 => 28
    | 0, 1, 4 => 1
    | 0, 1, 5 => 3
    | 1, 2, 5 => -30
    | 0, 2, 6 => 1
    | 1, 1, 7 => 8
    | 0, 2, 7 => 6
    | 0, 0, 8 => -12
    | 1, 2, 8 => 12
    | 0, 0, 9 => -4
    | 1, 0, 9 => -54
    | 0, 1, 9 => -82
    | 1, 2, 9 => 110
    | 0, 0, 10 => 1185
    | 1, 0, 10 => -28
    | 1, 1, 10 => -316
    | 0, 2, 10 => -170
    | 1, 2, 10 => 4
    | _, _, _ => 0
  else 0
theorem t_r1_zero : ∀ a, 66 ≤ a → t_r1 a = 0 := by
  intro a h
  unfold t_r1
  rw [if_neg (by omega)]
theorem r1_s0 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 0) = true := by decide +kernel
theorem r1_s1 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 1) = true := by decide +kernel
theorem r1_s2 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 2) = true := by decide +kernel
theorem r1_s3 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 3) = true := by decide +kernel
theorem r1_s4 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 4) = true := by decide +kernel
theorem r1_s5 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 5) = true := by decide +kernel
theorem r1_s6 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 6) = true := by decide +kernel
theorem r1_s7 : allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * 7) = true := by decide +kernel
theorem r1_slices : ∀ j < 8, allBin (lightOK w_r 6 t_r1 pv_r) 10 (2 ^ 10 * j) = true
  | 0, _ => r1_s0
  | 1, _ => r1_s1
  | 2, _ => r1_s2
  | 3, _ => r1_s3
  | 4, _ => r1_s4
  | 5, _ => r1_s5
  | 6, _ => r1_s6
  | 7, _ => r1_s7
  | j + 8, h => absurd h (by omega)

def t_r2 (acc : ℕ) : ℤ :=
  if acc < 66 then
    match acc % 2, acc / 2 % 3, acc / 6 with
    | 0, 0, 0 => -3183
    | 1, 0, 0 => 1680
    | 0, 1, 0 => 1680
    | 1, 1, 0 => -654
    | 0, 2, 0 => -660
    | 1, 2, 0 => -45
    | 0, 0, 1 => 480
    | 1, 0, 1 => -159
    | 0, 1, 1 => -159
    | 1, 2, 1 => 81
    | 0, 0, 2 => -38
    | 1, 2, 2 => 1
    | 1, 1, 3 => 3
    | 0, 2, 3 => 4
    | 1, 1, 4 => 1
    | 1, 2, 5 => -4
    | 0, 2, 6 => 1
    | 1, 1, 7 => 1
    | 0, 0, 8 => -1
    | 1, 2, 8 => 1
    | 1, 0, 9 => -9
    | 0, 1, 9 => -9
    | 1, 2, 9 => 15
    | 0, 0, 10 => 138
    | 1, 1, 10 => -36
    | 0, 2, 10 => -30
    | 1, 2, 10 => 3
    | _, _, _ => 0
  else 0
theorem t_r2_zero : ∀ a, 66 ≤ a → t_r2 a = 0 := by
  intro a h
  unfold t_r2
  rw [if_neg (by omega)]
theorem r2_s0 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 0) = true := by decide +kernel
theorem r2_s1 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 1) = true := by decide +kernel
theorem r2_s2 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 2) = true := by decide +kernel
theorem r2_s3 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 3) = true := by decide +kernel
theorem r2_s4 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 4) = true := by decide +kernel
theorem r2_s5 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 5) = true := by decide +kernel
theorem r2_s6 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 6) = true := by decide +kernel
theorem r2_s7 : allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * 7) = true := by decide +kernel
theorem r2_slices : ∀ j < 8, allBin (lightOK w_r 6 t_r2 pv_r) 10 (2 ^ 10 * j) = true
  | 0, _ => r2_s0
  | 1, _ => r2_s1
  | 2, _ => r2_s2
  | 3, _ => r2_s3
  | 4, _ => r2_s4
  | 5, _ => r2_s5
  | 6, _ => r2_s6
  | 7, _ => r2_s7
  | j + 8, h => absurd h (by omega)

def t_r3 (acc : ℕ) : ℤ :=
  if acc < 66 then
    match acc % 2, acc / 2 % 3, acc / 6 with
    | 0, 0, 0 => -6804
    | 1, 0, 0 => 4032
    | 0, 2, 0 => 5184
    | 1, 2, 0 => -2772
    | 0, 0, 1 => 1440
    | 1, 0, 1 => -567
    | 0, 2, 1 => -840
    | 1, 2, 1 => 162
    | 0, 0, 2 => -168
    | 1, 2, 2 => 80
    | 0, 2, 3 => 27
    | 1, 0, 5 => 9
    | 1, 2, 5 => -14
    | 0, 2, 7 => 3
    | 0, 0, 8 => -12
    | 1, 2, 8 => 20
    | 1, 0, 9 => -63
    | 1, 2, 9 => 18
    | 0, 0, 10 => 504
    | 0, 2, 10 => -384
    | _, _, _ => 0
  else 0
theorem t_r3_zero : ∀ a, 66 ≤ a → t_r3 a = 0 := by
  intro a h
  unfold t_r3
  rw [if_neg (by omega)]
theorem r3_s0 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 0) = true := by decide +kernel
theorem r3_s1 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 1) = true := by decide +kernel
theorem r3_s2 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 2) = true := by decide +kernel
theorem r3_s3 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 3) = true := by decide +kernel
theorem r3_s4 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 4) = true := by decide +kernel
theorem r3_s5 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 5) = true := by decide +kernel
theorem r3_s6 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 6) = true := by decide +kernel
theorem r3_s7 : allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * 7) = true := by decide +kernel
theorem r3_slices : ∀ j < 8, allBin (lightOK w_r 6 t_r3 pv_r) 10 (2 ^ 10 * j) = true
  | 0, _ => r3_s0
  | 1, _ => r3_s1
  | 2, _ => r3_s2
  | 3, _ => r3_s3
  | 4, _ => r3_s4
  | 5, _ => r3_s5
  | 6, _ => r3_s6
  | 7, _ => r3_s7
  | j + 8, h => absurd h (by omega)

def t_r4 (acc : ℕ) : ℤ :=
  if acc < 66 then
    match acc % 2, acc / 2 % 3, acc / 6 with
    | 0, 0, 0 => -1260
    | 1, 0, 0 => 700
    | 0, 1, 0 => 280
    | 1, 1, 0 => -112
    | 0, 2, 0 => 455
    | 1, 2, 0 => -315
    | 0, 0, 1 => 238
    | 1, 0, 1 => -84
    | 0, 1, 1 => -28
    | 0, 2, 1 => -92
    | 1, 2, 1 => 39
    | 0, 0, 2 => -25
    | 1, 0, 2 => -1
    | 1, 2, 2 => 6
    | 1, 1, 3 => 1
    | 0, 2, 3 => 4
    | 1, 0, 5 => 1
    | 1, 2, 5 => -2
    | 0, 2, 8 => 1
    | 1, 2, 8 => 3
    | 0, 0, 9 => -10
    | 1, 0, 9 => -6
    | 1, 2, 9 => 1
    | 0, 0, 10 => 105
    | 1, 0, 10 => -7
    | 1, 1, 10 => -8
    | 0, 2, 10 => -60
    | 1, 2, 10 => 14
    | _, _, _ => 0
  else 0
theorem t_r4_zero : ∀ a, 66 ≤ a → t_r4 a = 0 := by
  intro a h
  unfold t_r4
  rw [if_neg (by omega)]
theorem r4_s0 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 0) = true := by decide +kernel
theorem r4_s1 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 1) = true := by decide +kernel
theorem r4_s2 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 2) = true := by decide +kernel
theorem r4_s3 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 3) = true := by decide +kernel
theorem r4_s4 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 4) = true := by decide +kernel
theorem r4_s5 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 5) = true := by decide +kernel
theorem r4_s6 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 6) = true := by decide +kernel
theorem r4_s7 : allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * 7) = true := by decide +kernel
theorem r4_slices : ∀ j < 8, allBin (lightOK w_r 6 t_r4 pv_r) 10 (2 ^ 10 * j) = true
  | 0, _ => r4_s0
  | 1, _ => r4_s1
  | 2, _ => r4_s2
  | 3, _ => r4_s3
  | 4, _ => r4_s4
  | 5, _ => r4_s5
  | 6, _ => r4_s6
  | 7, _ => r4_s7
  | j + 8, h => absurd h (by omega)

def t_r5 (acc : ℕ) : ℤ :=
  if acc < 66 then
    match acc % 2, acc / 2 % 3, acc / 6 with
    | 0, 0, 0 => -19760
    | 1, 0, 0 => 7574
    | 0, 1, 0 => 11150
    | 1, 1, 0 => -2894
    | 0, 2, 0 => -7475
    | 1, 2, 0 => 2513
    | 0, 0, 1 => 3332
    | 1, 0, 1 => -756
    | 0, 1, 1 => -1259
    | 0, 2, 1 => 740
    | 1, 2, 1 => -453
    | 0, 0, 2 => -300
    | 0, 2, 2 => 1
    | 1, 2, 2 => 143
    | 1, 1, 3 => 24
    | 0, 1, 5 => 8
    | 1, 2, 5 => -25
    | 1, 1, 7 => 3
    | 0, 0, 8 => -22
    | 0, 2, 8 => 1
    | 1, 2, 8 => 33
    | 0, 1, 9 => -57
    | 1, 2, 9 => 39
    | 0, 0, 10 => 930
    | 1, 0, 10 => -14
    | 0, 1, 10 => -6
    | 1, 1, 10 => -346
    | 0, 2, 10 => -15
    | 1, 2, 10 => 7
    | _, _, _ => 0
  else 0
theorem t_r5_zero : ∀ a, 66 ≤ a → t_r5 a = 0 := by
  intro a h
  unfold t_r5
  rw [if_neg (by omega)]
theorem r5_s0 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 0) = true := by decide +kernel
theorem r5_s1 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 1) = true := by decide +kernel
theorem r5_s2 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 2) = true := by decide +kernel
theorem r5_s3 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 3) = true := by decide +kernel
theorem r5_s4 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 4) = true := by decide +kernel
theorem r5_s5 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 5) = true := by decide +kernel
theorem r5_s6 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 6) = true := by decide +kernel
theorem r5_s7 : allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * 7) = true := by decide +kernel
theorem r5_slices : ∀ j < 8, allBin (lightOK w_r 6 t_r5 pv_r) 10 (2 ^ 10 * j) = true
  | 0, _ => r5_s0
  | 1, _ => r5_s1
  | 2, _ => r5_s2
  | 3, _ => r5_s3
  | 4, _ => r5_s4
  | 5, _ => r5_s5
  | 6, _ => r5_s6
  | 7, _ => r5_s7
  | j + 8, h => absurd h (by omega)

theorem infeasible_d6_w2x3_1x10 : ¬ Feasible [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 6 := by
  rintro ⟨F, a, hrep, hdeg, h0, h1⟩
  have hsz : ∀ τ < 66, supSum (fun a => if a = τ then (1 : ℤ) else 0) pv_r 0 0 = sizes_r τ :=
    fun τ hτ => of_decide_eq_true (all_of_one _ 7 r_sizes τ (lt_of_lt_of_le hτ (by norm_num)))
  have hun := all_of_one _ 13 r_units
  have B : InBox (cnt 13 pv_r F) (fun _ => 0) sizes_r 66 := fun τ hτ =>
    ⟨cnt_nonneg _ _ _ _, le_of_le_of_eq (cnt_le_tot pv_r F τ) (hsz τ hτ)⟩
  have hz : cnt 13 pv_r F 0 ≤ 0 := le_of_eq (cnt_eq_zero 13 pv_r F 0 (fun x hx hd => by
    rw [(of_decide_eq_true (hun x hx)).1 hd]; exact h0))
  have B := box_set_hi B 0 0 hz
  have hu0 : (1 : ℤ) ≤ cnt 13 pv_r F 1 := by
    have hall : ∀ x < 2 ^ pv_r.length, dot pv_r x = 1 → F x = true := fun x hx hd => by
      obtain ⟨i, hi, rfl⟩ := (of_decide_eq_true (hun x hx)).2 (Or.inl hd)
      exact h1 i hi
    have e : cnt 13 pv_r F 1 = sizes_r 1 := (cnt_eq_tot pv_r F 1 hall).trans (hsz 1 (by norm_num))
    rw [e]; decide
  have B := box_set_lo B 1 1 hu0
  have hu1 : (2 : ℤ) ≤ cnt 13 pv_r F 2 := by
    have hall : ∀ x < 2 ^ pv_r.length, dot pv_r x = 2 → F x = true := fun x hx hd => by
      obtain ⟨i, hi, rfl⟩ := (of_decide_eq_true (hun x hx)).2 (Or.inr (Or.inl hd))
      exact h1 i hi
    have e : cnt 13 pv_r F 2 = sizes_r 2 := (cnt_eq_tot pv_r F 2 hall).trans (hsz 2 (by norm_num))
    rw [e]; decide
  have B := box_set_lo B 2 2 hu1
  have hu2 : (10 : ℤ) ≤ cnt 13 pv_r F 6 := by
    have hall : ∀ x < 2 ^ pv_r.length, dot pv_r x = 6 → F x = true := fun x hx hd => by
      obtain ⟨i, hi, rfl⟩ := (of_decide_eq_true (hun x hx)).2 (Or.inr (Or.inr (hd)))
      exact h1 i hi
    have e : cnt 13 pv_r F 6 = sizes_r 6 := (cnt_eq_tot pv_r F 6 hall).trans (hsz 6 (by norm_num))
    rw [e]; decide
  have B := box_set_lo B 6 10 hu2
  have id0 : ∑ τ ∈ Finset.range 66, t_r0 τ * cnt 13 pv_r F τ = 0 :=
    type_identity w_r pv_r t_r0 6 66 rfl
      (fun S hS => all_of_slices _ 10 8 r0_slices S (lt_of_lt_of_eq hS (by decide)))
      t_r0_zero F a hrep hdeg
  -- type (0, 2, 0): count ≥ 1
  have B := box_lo B id0 4 1 (by decide +kernel)
  have id1 : ∑ τ ∈ Finset.range 66, t_r1 τ * cnt 13 pv_r F τ = 0 :=
    type_identity w_r pv_r t_r1 6 66 rfl
      (fun S hS => all_of_slices _ 10 8 r1_slices S (lt_of_lt_of_eq hS (by decide)))
      t_r1_zero F a hrep hdeg
  -- type (0, 2, 1): count ≤ 6
  have B := box_hi B id1 10 6 (by decide +kernel)
  have id2 : ∑ τ ∈ Finset.range 66, t_r2 τ * cnt 13 pv_r F τ = 0 :=
    type_identity w_r pv_r t_r2 6 66 rfl
      (fun S hS => all_of_slices _ 10 8 r2_slices S (lt_of_lt_of_eq hS (by decide)))
      t_r2_zero F a hrep hdeg
  -- type (1, 2, 1): count ≤ 0
  have B := box_hi B id2 11 0 (by decide +kernel)
  have id3 : ∑ τ ∈ Finset.range 66, t_r3 τ * cnt 13 pv_r F τ = 0 :=
    type_identity w_r pv_r t_r3 6 66 rfl
      (fun S hS => all_of_slices _ 10 8 r3_slices S (lt_of_lt_of_eq hS (by decide)))
      t_r3_zero F a hrep hdeg
  -- type (0, 2, 1): count ≥ 4
  have B := box_lo B id3 10 4 (by decide +kernel)
  have id4 : ∑ τ ∈ Finset.range 66, t_r4 τ * cnt 13 pv_r F τ = 0 :=
    type_identity w_r pv_r t_r4 6 66 rfl
      (fun S hS => all_of_slices _ 10 8 r4_slices S (lt_of_lt_of_eq hS (by decide)))
      t_r4_zero F a hrep hdeg
  -- type (1, 2, 0): count ≥ 1
  have B := box_lo B id4 5 1 (by decide +kernel)
  have id5 : ∑ τ ∈ Finset.range 66, t_r5 τ * cnt 13 pv_r F τ = 0 :=
    type_identity w_r pv_r t_r5 6 66 rfl
      (fun S hS => all_of_slices _ 10 8 r5_slices S (lt_of_lt_of_eq hS (by decide)))
      t_r5_zero F a hrep hdeg
  exact box_false B id5 (by decide +kernel)

/-! ## Summary theorems -/

/-- The weight lists handled at degree bound 6 (target sensitivity 19). -/
def configs6 : List (List ℕ) :=
  [[5, 3],
   [5, 2, 2],
   [4, 4, 1],
   [3, 3, 3, 1],
   [4, 3, 2, 1],
   [3, 3, 2, 2, 1],
   [4, 2, 2, 2, 1],
   [3, 2, 2, 2, 2, 1],
   [2, 2, 2, 2, 2, 2, 1],
   [5, 2, 1, 1, 1],
   [4, 3, 1, 1, 1, 1],
   [3, 3, 2, 1, 1, 1, 1],
   [4, 2, 2, 1, 1, 1, 1],
   [3, 2, 2, 2, 1, 1, 1, 1],
   [2, 2, 2, 2, 2, 1, 1, 1, 1],
   [5, 1, 1, 1, 1, 1, 1],
   [3, 3, 1, 1, 1, 1, 1, 1, 1],
   [4, 2, 1, 1, 1, 1, 1, 1, 1],
   [3, 2, 2, 1, 1, 1, 1, 1, 1, 1],
   [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1],
   [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

-- CLAIM: partial
/-- Degree 6, sensitivity 19 (which would give `log 19 / log 6 ≈ 1.643 > log₃ 6 ≈ 1.631`): none of the
23 weight lists in `configs6` admits an outer function.  These are exactly the multisets of
weights in `1..5`, with block sizes `1, 3, 6, 9, 13`, that reach 19 inputs with at most 13 outer
variables. -/
theorem no_outer_function_deg6_sens19 : ∀ w ∈ configs6, ¬ Feasible w 6 := by
  intro w hw
  simp only [configs6, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact infeasible_d6_w5_3
  · exact infeasible_d6_w5_2x2
  · exact infeasible_d6_w4x2_1
  · exact infeasible_d6_w3x3_1
  · exact infeasible_d6_w4_3_2_1
  · exact infeasible_d6_w3x2_2x2_1
  · exact infeasible_d6_w4_2x3_1
  · exact infeasible_d6_w3_2x4_1
  · exact infeasible_d6_w2x6_1
  · exact infeasible_d6_w5_2_1x3
  · exact infeasible_d6_w4_3_1x4
  · exact infeasible_d6_w3x2_2_1x4
  · exact infeasible_d6_w4_2x2_1x4
  · exact infeasible_d6_w3_2x3_1x4
  · exact infeasible_d6_w2x5_1x4
  · exact infeasible_d6_w5_1x6
  · exact infeasible_d6_w3x2_1x7
  · exact infeasible_d6_w4_2_1x7
  · exact infeasible_d6_w3_2x2_1x7
  · exact infeasible_d6_w2x4_1x7
  · exact infeasible_d6_w4_1x10
  · exact infeasible_d6_w3_2_1x10
  · exact infeasible_d6_w2x3_1x10

/-- The weight lists handled at degree bound 5 (target sensitivity 14). -/
def configs5 : List (List ℕ) :=
  [[3, 3, 1, 1],
   [4, 2, 1, 1],
   [3, 2, 2, 1, 1],
   [2, 2, 2, 2, 1, 1],
   [4, 1, 1, 1, 1, 1],
   [3, 2, 1, 1, 1, 1, 1],
   [2, 2, 2, 1, 1, 1, 1, 1],
   [3, 1, 1, 1, 1, 1, 1, 1, 1],
   [2, 2, 1, 1, 1, 1, 1, 1, 1, 1]]

-- CLAIM: partial
/-- Degree 5, sensitivity 14 (which would give `log 14 / log 5 ≈ 1.640 > log₃ 6 ≈ 1.631`): none of the
9 weight lists in `configs5` admits an outer function.  These are exactly the multisets of
weights in `1..4`, with block sizes `1, 3, 6, 9`, that reach 14 inputs with at most 11 outer
variables. -/
theorem no_outer_function_deg5_sens14 : ∀ w ∈ configs5, ¬ Feasible w 5 := by
  intro w hw
  simp only [configs5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact infeasible_d5_w3x2_1x2
  · exact infeasible_d5_w4_2_1x2
  · exact infeasible_d5_w3_2x2_1x2
  · exact infeasible_d5_w2x4_1x2
  · exact infeasible_d5_w4_1x5
  · exact infeasible_d5_w3_2_1x5
  · exact infeasible_d5_w2x3_1x5
  · exact infeasible_d5_w3_1x8
  · exact infeasible_d5_w2x2_1x8

/-- The weight lists handled at degree bound 7 (target sensitivity 24). -/
def configs7 : List (List ℕ) :=
  [[6, 3],
   [4, 4, 3],
   [3, 3, 3, 3],
   [4, 3, 3, 2],
   [6, 2, 2],
   [4, 4, 2, 2],
   [3, 3, 3, 2, 2],
   [4, 3, 2, 2, 2],
   [3, 3, 2, 2, 2, 2],
   [4, 2, 2, 2, 2, 2],
   [3, 2, 2, 2, 2, 2, 2],
   [2, 2, 2, 2, 2, 2, 2, 2],
   [5, 4, 1, 1],
   [5, 3, 2, 1, 1],
   [5, 2, 2, 2, 1, 1],
   [4, 3, 3, 1, 1, 1],
   [6, 2, 1, 1, 1],
   [4, 4, 2, 1, 1, 1],
   [3, 3, 3, 2, 1, 1, 1],
   [4, 3, 2, 2, 1, 1, 1],
   [3, 3, 2, 2, 2, 1, 1, 1],
   [4, 2, 2, 2, 2, 1, 1, 1],
   [3, 2, 2, 2, 2, 2, 1, 1, 1],
   [2, 2, 2, 2, 2, 2, 2, 1, 1, 1],
   [5, 3, 1, 1, 1, 1, 1],
   [5, 2, 2, 1, 1, 1, 1, 1],
   [6, 1, 1, 1, 1, 1, 1],
   [4, 4, 1, 1, 1, 1, 1, 1],
   [3, 3, 3, 1, 1, 1, 1, 1, 1],
   [4, 3, 2, 1, 1, 1, 1, 1, 1],
   [3, 3, 2, 2, 1, 1, 1, 1, 1, 1],
   [4, 2, 2, 2, 1, 1, 1, 1, 1, 1],
   [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1],
   [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1],
   [5, 2, 1, 1, 1, 1, 1, 1, 1, 1],
   [4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

-- CLAIM: partial
/-- Degree 7, sensitivity 24 (which would give `log 24 / log 7 ≈ 1.633 > log₃ 6 ≈ 1.631`): none of the
39 weight lists in `configs7` admits an outer function.  These are exactly the multisets of
weights in `1..6`, with block sizes `1, 3, 6, 9, 13, 18`, that reach 24 inputs with at most 12 outer
variables. -/
theorem no_outer_function_deg7_sens24 : ∀ w ∈ configs7, ¬ Feasible w 7 := by
  intro w hw
  simp only [configs7, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact infeasible_d7_w6_3
  · exact infeasible_d7_w4x2_3
  · exact infeasible_d7_w3x4
  · exact infeasible_d7_w4_3x2_2
  · exact infeasible_d7_w6_2x2
  · exact infeasible_d7_w4x2_2x2
  · exact infeasible_d7_w3x3_2x2
  · exact infeasible_d7_w4_3_2x3
  · exact infeasible_d7_w3x2_2x4
  · exact infeasible_d7_w4_2x5
  · exact infeasible_d7_w3_2x6
  · exact infeasible_d7_w2x8
  · exact infeasible_d7_w5_4_1x2
  · exact infeasible_d7_w5_3_2_1x2
  · exact infeasible_d7_w5_2x3_1x2
  · exact infeasible_d7_w4_3x2_1x3
  · exact infeasible_d7_w6_2_1x3
  · exact infeasible_d7_w4x2_2_1x3
  · exact infeasible_d7_w3x3_2_1x3
  · exact infeasible_d7_w4_3_2x2_1x3
  · exact infeasible_d7_w3x2_2x3_1x3
  · exact infeasible_d7_w4_2x4_1x3
  · exact infeasible_d7_w3_2x5_1x3
  · exact infeasible_d7_w2x7_1x3
  · exact infeasible_d7_w5_3_1x5
  · exact infeasible_d7_w5_2x2_1x5
  · exact infeasible_d7_w6_1x6
  · exact infeasible_d7_w4x2_1x6
  · exact infeasible_d7_w3x3_1x6
  · exact infeasible_d7_w4_3_2_1x6
  · exact infeasible_d7_w3x2_2x2_1x6
  · exact infeasible_d7_w4_2x3_1x6
  · exact infeasible_d7_w3_2x4_1x6
  · exact infeasible_d7_w2x6_1x6
  · exact infeasible_d7_w5_2_1x8
  · exact infeasible_d7_w4_3_1x9
  · exact infeasible_d7_w3x2_2_1x9
  · exact infeasible_d7_w4_2x2_1x9
  · exact infeasible_d7_w5_1x11

end DegreeVsSensitivityExponent
