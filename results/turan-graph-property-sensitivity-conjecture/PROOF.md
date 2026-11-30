# Proof

The Lean file [`TuranGraphPropertySensitivityConjecture.lean`](TuranGraphPropertySensitivityConjecture.lean) is the proof of record; this page keeps the written argument the Lean proof was built from.

## Written sketch (claude)

# Sketch (claude): Turán's graph-property sensitivity conjecture, n = 6 and n = 7

## (1) Exact claim

For n = 6 and n = 7: every nontrivial graph property on n labelled vertices (any Boolean
function of the C(n,2) possible edges that is invariant under relabelling the vertices and is
not constant; monotonicity NOT assumed) has sensitivity at least n − 1.

Lean statements (file `Turan67.lean`, namespace `TuranSensitivity`):

```lean
def flip (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (symmDiff G.edgeSet {e})
def IsGraphProperty (f : SimpleGraph V → Bool) : Prop :=
  ∀ G H : SimpleGraph V, Nonempty (G ≃g H) → f G = f H
def sensitivityAt (f : SimpleGraph V → Bool) (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun e : Sym2 V => ¬ e.IsDiag ∧ f (flip G e) ≠ f G).card

theorem turan_six (f : SimpleGraph (Fin 6) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : ∃ G, 5 ≤ sensitivityAt f G
theorem turan_seven (f : SimpleGraph (Fin 7) → Bool) (hf : IsGraphProperty f)
    (hnt : ∃ G H, f G ≠ f H) : ∃ G, 6 ≤ sensitivityAt f G
```

Tiers: (A) full conjecture, all n: not attempted, open. (B) n = 6, 7, 8 in Lean. (C) n = 6, 7
in Lean. Claimed tier: see "Status" at the end.

## (2) Kind

partial (new small cases of a named open conjecture; the literature records n ≤ 5 only).

## (3) Proof, step by step

1. A graph property is a 2-colouring `v` of the isomorphism classes of graphs on n vertices
   (156 classes for n = 6, 1044 for n = 7, 12346 for n = 8). For a class representative `R`
   and each of the C(n,2) vertex pairs `e`, record the class `nb(R, e)` of `R` with `e` flipped.
   Sensitivity ≤ k = n − 2 everywhere means: for each class c, at most k pairs e have
   `v(nb(c, e)) ≠ v(c)` (constraint `Sat`).
2. Combinatorial core: if `Sat v` and `v(empty graph) = false` then `v` is false on every class.
   (Then by complementing, any `Sat` colouring is constant, contradiction with nontrivial.)
   Proved by an explicit refutation: classes are processed by increasing number of edges; for
   each class c, "c is true while all earlier classes are false" is refuted by a small tree
   with three node kinds:
   - `leaf c`: the already-assigned neighbours of c with the opposite value number > k pairs;
   - `unit c c'`: the opposite-valued neighbours of c plus the pairs leading to c' number > k,
     so c' must have the value of c;
   - `split c`: case split on the value of class c.
   Total tree sizes found: n = 5: 64 nodes, n = 6: 459, n = 7: 3336 (42 splits, depth ≤ 11).
   Observation that makes it small: once every graph with ≤ n − 2 edges is false, a true graph
   with m ≥ n − 1 edges whose m one-edge-deleted subgraphs are all false has sensitivity ≥ m,
   so the classes with ≥ n − 1 edges fall immediately. The whole difficulty of the conjecture
   sits in graphs with at most n − 2 edges.
3. Lean bridge (generic in n, no `sorry`):
   - graphs on `Fin n` are encoded as bit masks (`mkG n m`), pair {a<b} ↦ bit b(b−1)/2 + a;
   - `flip (mkG n m) s(a,b) = mkG n (m xor 2^code a b)`;
   - each recorded neighbour relation comes with a packed vertex permutation; `permCheck`
     verifies it and yields `Nonempty (mkG n m ≃g mkG n m')`;
   - coverage: every graph is isomorphic to a representative, by induction on its edge set
     (empty graph is representative 0; flips of representatives land on representatives;
     isomorphisms transport flips), so no table over all 2^C(n,2) masks is needed;
   - the diff-count of class c is at most `sensitivityAt f (rep c)`, via an injection of the
     pair list into `Sym2 (Fin n)`;
   - `Data.main`: a valid certificate gives `∃ G, k + 1 ≤ sensitivityAt f G`.
4. Kernel checks (`decide +kernel`, sliced): `isoRange` (all neighbour isomorphisms),
   `runSteps` (the refutation trees), and small side conditions (pair-code injectivity etc.).

## Falsification done first

- SAT (CaDiCaL via PySAT, `search.py`): "exists a non-constant colouring with all sensitivities
  ≤ n − 2" is UNSAT for n = 3, 4, 5, 6, 7 (each < 3 s). With the bound relaxed to n − 1 it is
  SAT for n = 5, 6, 7, so the encoding is not vacuous and n − 1 is tight there.
- Independent custom DPLL (`dpll.py`) reproduces UNSAT and emits the tree certificate.
- n = 8: class table computed (12346 classes, `classes_big.py`); result reported under Status.

## (4) Mathlib facts used

`SimpleGraph.fromEdgeSet_adj`, `SimpleGraph.fromEdgeSet_edgeSet`, `SimpleGraph.Iso` (trans,
map_rel_iff), `Sym2.eq_iff`, `Sym2.eq_swap`, `Sym2.mk_isDiag_iff`, `Set.mem_symmDiff`,
`Finset.induction_on`, `Finset.card_le_card`, `List.toFinset_card_of_nodup`,
`List.Nodup.map_on`, `List.countP_mono_left`, `Nat.testBit_xor`, `Nat.testBit_or`,
`Nat.testBit_two_pow`, `Finite.injective_iff_bijective`, `Equiv.ofBijective`.

## (5) Confidence it formalizes in under 2 hours

High: it is already formalized. See Status.

## (6) Frontier

- Conjecture: Turán 1984 (IPL 18). Verified by Turán for n ≤ 5 (as quoted on TCS Stack
  Exchange; Karpas 2016 still lists the conjecture as unresolved).
- General lower bounds: ⌊n/4⌋ (Turán 1984), 6n/17 (Sun 2011), ⌊n/2⌋ for large n
  (Karpas 2016, https://arxiv.org/abs/1609.05320); monotone case n − 1 (Wegener 1985).
- For n = 6, 7 the general bounds give only 3; the claim gives the conjectured 5 and 6.

## Honest assessment of weight

This is a finite verification of new small cases (n = 6, 7), not a general bound. The SAT
instances are easy (seconds), so the novelty is "nobody recorded it + it is kernel-checked",
not difficulty. A researcher would cite it as evidence, not as progress on the asymptotic
question. The structural by-product (everything reduces to graphs with ≤ n − 2 edges) is the
natural starting point for a general attack.

## Status

- PROVED AND KERNEL-CHECKED (tier C): `turan_six` and `turan_seven` in
  `work/turan-graph-property-sensitivity-conjecture/Turan67.lean`. Compiles with
  `lake env lean` in about 10 minutes, no errors, no `sorry`;
  `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both.
  The file is generated: `py -3.12 gen.py Turan67.lean 6 7` (generic part in `Generic.lean`,
  certificate from `dpll.py`).
- n = 8: UNSAT by SAT in 50 s on the 12346-class table (and SAT with bound 7), so the
  conjecture also holds for n = 8, but this is NOT Lean-checked. The same Lean checker would
  work; cost is about 21x the n = 7 run for the 345,688 neighbour isomorphisms, and the packed
  tables should be split per class first (est. 3 to 5 CPU-hours). My pure-Python tree
  extractor for n = 8 did not finish in 45 minutes (slow branching heuristic, not a hard
  instance) and was stopped.
- Not attempted: the general conjecture or a general bound beyond floor(n/2).

