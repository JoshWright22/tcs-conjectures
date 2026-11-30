# Proof

The Lean file [`PluralityProblemWithThreeColours.lean`](PluralityProblemWithThreeColours.lean) is the proof of record; this page keeps the written argument the Lean proof was built from.

## Written sketch (claude)

# Sketch (claude): plurality problem with three colours, exact values for small n

Source: Aigner, De Marco, Montangero, "The plurality problem with three colors and more",
TCS 337 (2005) 319-330. n balls, each coloured with one of 3 colours. Paul asks "are balls
x, y the same colour?", Carole answers yes/no. Paul must end by naming a ball of the plurality
colour (colour class strictly larger than each other class) or by stating there is none.
L3(n) = worst-case number of questions of the best strategy. Paper: 3⌊n/2⌋ − 2 ≤ L3(n) ≤ ⌊5n/3⌋ − 2;
its Section 5 names closing this gap as the first open question.

## Tiers

- Tier 1 (full result, NOT in reach): L3(n) = ⌊5n/3⌋ − 2 for all n ≥ 2 (Aigner's conjecture).
- Tier 2 (proposed claim): L3(n) = ⌊5n/3⌋ − 2 for every 2 ≤ n ≤ 8, i.e.
  L3(2..8) = 1, 3, 4, 6, 8, 9, 11. New exact values (strictly above the published lower bound):
  L3(5) = 6 (paper: 4..6), L3(6) = 8 (7..8), L3(7) = 9 (7..9), L3(8) = 11 (10..11).
- Tier 3 (fallback, smallest file): L3(6) = 8 (the first even n where the published bounds differ),
  optionally with L3(5) = 6.

## (1) Exact claim

For n ∈ {2,...,8}: there is a comparison decision tree of depth ⌊5n/3⌋ − 2 that is correct on all
3^n colourings, and no correct decision tree has smaller depth. So the paper's upper bound is tight
and its lower bound is not, for n = 5, 6, 7, 8.

Computed only, not proposed for Lean: L3(9) = 13 and L3(10) = 14 (also = ⌊5n/3⌋ − 2). n = 11 did not
finish in 4 minutes.

## (2) Kind

partial (new exact values of the quantity; a strict extension of the range where L3 is known:
before, L3(n) was pinned only where the two bounds coincide, n ∈ {2, 4}, plus the trivial n = 3).

## (3) Proof / witness

Everything is a finite certificate, checked by bitmask arithmetic over the 3^n colourings.
Files in this folder (`cert_n3.json` ... `cert_n8.json`, written by `gen_cert.py N`):

- `tree`: Paul's strategy. `{"q":[i,j],"yes":T,"no":T}` or `{"leaf": a}` (a = ball, −1 = "no plurality").
  Upper bound check: walk the tree carrying the set of colourings consistent with the answers;
  at leaf a every remaining colouring has a in the plurality class; at leaf −1 none has a plurality.
- `entries`: Carole's adversary certificate. Entry = `{bound b, cons, hints}`; `cons` is a list of
  answered comparisons `[i, j, ans]` (ans 1 = same) describing a knowledge state S = set of colourings
  satisfying them. Meaning of an entry: "no decision tree of depth < b is correct on S".
  Entry 0 is the empty state (all colourings) with b = L3(n).
  Check for an entry with b ≥ 1:
  1. S is not terminal: some colouring in S has a plurality, and for every ball a some colouring in S
     has a outside the plurality class (so no leaf is correct on S).
  2. If b ≥ 2: for every pair x < y (in this order: (0,1),(0,2),...,(n−2,n−1)) the hint
     `[ans, idx, perm]` gives Carole's answer, a target entry idx with bound ≥ b − 1, and a
     permutation of the balls with  perm(S_idx) ⊆ S ∩ {answer ans to x:y}, where perm(S_idx) is the
     state given by the target's constraints with i ↦ perm[i].
  Soundness (induction on b): a tree of depth < b correct on S is not a leaf (1); its root asks some
  x:y; the subtree on Carole's answer has depth < b − 1 and is correct on S ∩ {ans}, hence on the
  subset perm(S_idx); relabelling the subtree's balls by perm⁻¹ gives a tree of the same depth
  correct on S_idx, contradicting the target entry. (Queries with x = y, or y < x, reduce to these:
  x:x is always "yes" and keeps S; orientation is symmetric.)

Certificate sizes: n=5: 24 states, tree 35 nodes; n=6: 82 states (15 hints each), tree 119 nodes;
n=7: 286 states, tree 259 nodes; n=8: 1985 states (28 hints each), tree 751 nodes.

### What was run (falsify first)

- `solver.rs` (Rust, exact minimax with memo over knowledge graphs up to isomorphism; terminal test by
  enumerating proper 3-colourings of the component graph): L3(1..10) = 0,1,3,4,6,8,9,11,13,14.
  Matches ⌊5n/3⌋ − 2 for 2 ≤ n ≤ 10; never below the paper's lower bound, never above its upper bound.
  n = 10 took 45 s.
- `gen_cert.py` (Python, written separately; terminal test and forced answers by bitmasks over all 3^n
  colourings rather than by graph colouring): same values for n = 3..8, then builds the tree and the
  adversary certificate and re-checks both with `check_tree` / `check_cert` (plain big-int AND/compare,
  the same check Lean would do). All six pass.
- Hand check n = 3: a:b, a:c, b:c are all needed when every answer is "no" (3 questions), paper's lower
  bound formula gives only 1 there, so the odd-n lower bound in the paper is visibly weak.

## (4) Lean plan and facts needed

No `native_decide` (house rule), so the check must run in the kernel: use `Nat` bitmasks
(`Nat.land`, `Nat.lor`, `Nat.shiftLeft`, `Nat.testBit` are GMP-accelerated in the kernel; a state for
n = 6 is one 729-bit number). Prove with `by decide +kernel` (or `rfl` on a `Bool`).

Statement (our own definitions, plus ≥ 3 sanity tests):

```lean
inductive Tree (n : ℕ) | leaf (ans : Option (Fin n)) | ask (i j : Fin n) (yes no : Tree n)
def Tree.depth, Tree.run (c : Fin n → Fin 3) : Option (Fin n)   -- follow answers c i = c j
def count (c) (k : Fin 3) : ℕ := (Finset.univ.filter (c · = k)).card
def IsPlur (c) (a : Fin n) : Prop := ∀ k, k ≠ c a → count c k < count c (c a)
def Correct (t : Tree n) : Prop := ∀ c, match t.run c with
  | some a => IsPlur c a | none => ¬ ∃ a, IsPlur c a
theorem L3_six : (∃ t : Tree 6, Correct t ∧ t.depth = 8) ∧ ∀ t : Tree 6, Correct t → 8 ≤ t.depth
```

Steps:
1. Encoding: `enc c = ∑ i, c i * 3^i`, `digit x i = x / 3^i % 3`; lemma `digit (enc c) i = c i`,
   `enc c < 3^n` (`Nat.ofDigits`/`Fin` sum lemmas, or direct induction for a `List`-of-digits version).
2. `mkMask (P : ℕ → Bool) = (List.range (3^n)).foldl (fun m x => if P x then m ||| 1 <<< x else m) 0`
   with `x < 3^n → (mkMask P).testBit x = P x` (`Nat.testBit_or`, `Nat.testBit_shiftLeft`,
   `Nat.testBit_and`, induction on the range).
3. `CorrectOn (S : ℕ) t := ∀ c, S.testBit (enc c) → (leaf condition for t.run c)`; `Correct t ↔ CorrectOn full t`.
   Lemmas: monotone in S (subset = `T &&& S = T`), restriction to an answer,
   relabelling (`Tree.map (σ : Fin n → Fin n)`, depth preserved, `(t.map σ).run c = (t.run (c ∘ σ)).map σ`,
   plurality invariant under a bijection: `Equiv.Perm`, `Finset.card_bij`/`Fintype.card_congr`).
4. Boolean checkers `checkTree : TreeData → ℕ → Bool` and `checkCert : List Entry → Bool` exactly as
   in `gen_cert.py`, soundness theorems, then `decide +kernel` on the generated data
   (a small Python script turns `cert_n6.json` into Lean literals; permutations as `List ℕ`
   checked to be permutations by the checker itself).
5. Use a binary tree or chunked lists for entry lookup if `List.get` is too slow for n = 8.

Simpler alternative for step 3 if the relabelling lemma is painful: regenerate the certificate without
permutations (labelled states only); it is larger but needs only monotonicity.

## (5) Confidence it formalizes in under 2 hours

- Tier 3 (L3(6) = 8, optionally L3(5) = 6): Med. The data is tiny (82 states); the risk is the
  ~300 lines of bridging lemmas (encoding, mask semantics, relabelling), not the computation.
- Tier 2 (all n ≤ 8 with one generic checker): Low-Med inside 2 hours (n = 8 has 1985 states × 28
  hints and 6561-bit masks; kernel time should be fine, elaborating the big literal may not be).
  Recommended order: n = 6 first, then 5 and 7 with the same checker, n = 8 last.

## (6) Frontier

Best previously known on this exact question: 3⌊n/2⌋ − 2 ≤ L3(n) ≤ ⌊5n/3⌋ − 2
(Aigner, De Marco, Montangero 2005, https://doi.org/10.1016/j.tcs.2004.12.035, preprint
https://iris.unimore.it/bitstream/11380/305208/1/plurality_journal.pdf); the gap is listed there as
open and the upper bound is conjectured sharp (noted in Gerbner, Lenger, Vizer,
https://arxiv.org/abs/1708.05864, which solves a different model with query size 3). Two web searches
found no table of exact small values and no improved deterministic lower bound; the dossier's
Ideosphere/GitHub items are unrelated to this problem.

