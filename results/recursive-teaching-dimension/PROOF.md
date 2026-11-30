# Proof

The Lean file [`RecursiveTeachingDimension.lean`](RecursiveTeachingDimension.lean) is the proof of record; this page keeps the written argument the Lean proof was built from.

## Written sketch (claude)

# Sketch (Claude, round 2): recursive teaching dimension vs VC dimension

## Verdict: no claim is provable now; one concrete deep target

Nothing here is both new and provable in Lean today. This round adds a new reduction (pointed classes), two
search programs that are far faster than last round's, and a sharper list of what is excluded.
The earlier round's notes are kept in section 3e.

Notation: TS_min(C) = least number of labels that single out some concept of C. "(d,t)" means a class with
VCD <= d and TS_min >= t. Beating the 5/3 record needs (3,6), (4,7), (5,9), ...; the VCD-2 question needs (2,4).

## 1. Exact claim

None.

Tiers I wrote down first, strongest first, and how each ended:
1. A witness: a (2,4), (3,6) or (4,7) class. Not found (section 3b, 3c).
2. Theorem: every finite class of VCD <= 2 has a concept taught by 5 labels (improves the recorded bound 6).
   Reduced to one rigid case, not closed (section 3d).
3. A bounded-domain exclusion (for example no (2,4) class on 8 points). Not Lean-checkable here without
   `native_decide`, so not pursued.

## 2. Kind

None (the JSON field carries `partial` only because it needs a value).

## 3. What I did

### 3a. Dossier
- Zenodo 10.5281/zenodo.24120154 (Kudriashov / Athanor, Nov 2026): every (3,6)-pattern class has TS_min <= 2, so
  f(3,6) = 2. Proved on paper, not in Lean; it is their result, so I did not re-prove it.
- Zenodo 10.5281/zenodo.24139695: a bundle containing the same result. Nothing more on this problem.
- Ideosphere tsmin-census: exact census on at most 5 points. No overlap with what follows.
- Hu, Wu, Li, Wang 2017, section 4, still records 3 <= max RTD <= 6 for VCD 2.
- Chen, Cheng, Tang 2016, Figure 3: solver exclusions (2,4) n <= 7, (3,5) n <= 7, (3,6) n <= 8, (4,7) n <= 8.

### 3b. New reduction: pointed classes (proved by hand, checked by computer on the known case)
Call F, a set of nonzero words in {0,1}^m, a pointed (d,t)-class if
- VCD(F ∪ {0}) <= d,
- every a in F needs at least t labels to be singled out inside F ∪ {0} (the word 0 itself may be cheap),
- for every a in F: z(a) + tau(F) >= t, where z(a) is the least number of coordinates on which a is 0 that
  single out a inside F, and tau(F) is the least size of a set meeting the support of every member of F.

Lemma. Then G = (F x {0}) ∪ ({0} x F), on 2m points, has VCD <= d and TS_min >= t.

Proof. VCD: a set U meeting both blocks cannot be shattered, because the trace that is 1 on a point of each
block never occurs; inside one block the traces of G are those of F ∪ {0}.
Teaching: take (a,0) and labels T = T1 ∪ T2. The concepts agreeing with it are (a',0) with a' = a on T1, and (0,b)
when a = 0 on T1 and b = 0 on T2. If a is not 0 on T1, then T1 singles out a in F ∪ {0}, so |T1| >= t.
Otherwise T1 singles out a in F using zeros only and T2 meets every support, so |T| >= z(a) + tau(F) >= t.
The other block is symmetric. QED.

So only one concept has to be exempt from being hard, and the domain halves. Check: a pointed (2,3)-class exists
on 4 points (8 words); glued, it gives VCD 2 and TS_min 3 on 8 points, recomputed by `rtd_tools.py`. An unpointed
(2,3)-class needs 5 points.

### 3c. Searches (falsify first). All answers are for the stated restricted family only.
Programs: `lazy4.py` (words of weight <= w and their complements, invariant under "rotate by one, then
complement"; only low-weight words are enumerated, so n can reach 32) and `lazy5.py` (pointed classes, cyclic
or no symmetry). Both add clauses lazily and re-check every SAT answer with independent code. Sanity checks:
`lazy4.py` finds a (3,5) class on 12 points with 112 concepts in 0.2 s (weights <= 3), and new ones on 22 points
(330 concepts) and 24 points (360 concepts).

| target | family | UNSAT (none exists in the family) | not finished |
|---|---|---|---|
| (2,4) | weights <= 3 + complements | n = 8, 10, ..., 32 | - |
| (2,4) | weights <= 4 + complements | n = 8, 10, ..., 22 | - |
| (2,4) | pointed, cyclic | m = 6..16 (glued: up to 32 points) | m >= 17 |
| (2,4) | pointed, no symmetry | m = 5, 6 | m = 7 |
| (3,6) | weights <= 3 + complements | n = 10, 12, ..., 20 | - |
| (3,6) | weights <= 4 + complements | n = 10, 12, ..., 22 | n = 24 |
| (3,6) | weights <= 5 + complements | n = 12, 14, 16 | n = 18 |
| (3,6) | pointed, cyclic | m = 8..12 | m >= 13 |
| (4,7) | weights <= 3 + complements | n = 10, 12, ..., 20 | - |
| (4,7) | weights <= 4 + complements | n = 10, 12, 14, 16 | n = 18..24 |
| (4,7) | weights <= 5 + complements | - | n = 14..20 |
| (4,7) | pointed, cyclic | m = 8, 9, 10 | m >= 11 |
| (3,5) | weights <= 3 + complements | n = 8..11, 13, 14, 16, 18, 20 (exists at 12, 22, 24) | - |
| (3,5) | pointed, cyclic | m = 6..12 | m = 13 |

No witness. These are my own solver runs without certificates: search notes, not results.

A side observation, also only a search note: on at most 6 points no class of VCD <= 2 has every nonempty 2-cell
(two labels fixed) of size >= 3 (`thick_search.py`). "Every VCD-2 class has two labels consistent with at most
two concepts" would give RTD <= 3 for VCD 2; I have no proof and 7 points did not finish.

### 3d. Upper bound for VCD 2: what is proved and what is missing
Assume VCD(C) <= 2 and no concept is taught by 5 labels. Let A = C[Y = b] be a nonempty cell with |Y| = 4 of
least size k.
- If VCD(A) <= 1, some c in A is singled out inside A by one coordinate, so 5 labels teach c. Contradiction.
- So A shatters a pair Z = {s,t}. For y in Y let M_y be the set of Z-patterns that never occur together with
  y != b_y; it is nonempty because (y,s,t) is not shattered. If M_y and M_y' shared a pattern p, the 4-cell
  C[Y minus {y,y'} = b, Z = p] would be a nonempty proper subset of A. So the four sets are pairwise disjoint
  singletons: a bijection y_p <-> p with "y_p flipped implies Z != p" in all of C.
- Consequences I derived: with a_p = |A[Z = p]|, the set C[Y = b with y_u flipped, Z = p] has at least k - a_p
  concepts for every u != p; concepts with two coordinates of Y flipped all share one Z-pattern.
- These constraints are consistent as a weighted pattern system on the six named coordinates, so no contradiction
  is available without splitting the clusters by further coordinates. I found no extremal choice that closes
  that regress. A test for small counterexamples to the rigid case is vacuous: such a class would already have
  TS_min >= 5.

### 3e. Carried over from round 1 (not repeated)
Cyclic and negacyclic searches over all weights: (2,4) UNSAT for n = 8..22 (cyclic) and 6..20 (negacyclic);
(3,6) UNSAT for n = 9..13 (cyclic), 9..14 (negacyclic); (4,7) UNSAT for n = 9, 10 (cyclic), 9..12 (negacyclic).

## 4. Mathlib facts needed

None now. For a witness: a finite `decide` over bitmasks (no (d+1)-set shattered; every concept and every
(t-1)-set has a second concept agreeing on it). The gluing lemma of 3b would let Lean check the small pointed
class on m points and conclude for 2m points; it needs only `Finset` / `Fintype` basics on `Fin m -> Bool`.

## 5. Confidence it formalizes in under 2 hours

Not applicable (no claim). If a pointed witness on at most 12 points is found: High.

## 6. Frontier

- Ratio: max RTD/VCD >= 5/3, Chen, Cheng, Tang, NeurIPS 2016, https://eccc.weizmann.ac.il/report/2016/065/
- VCD 2: 3 <= max RTD <= 6 (same paper; restated by Hu et al. 2017, https://arxiv.org/abs/1702.05677).
- (3,6)-pattern classes: RTD <= 2, Kudriashov Nov 2026, https://doi.org/10.5281/zenodo.24120154
- General: RTD = O(d^2), Hu, Wu, Li, Wang 2017.

## 7. Deep target

Find a pointed (4,7)-class (ratio 7/4 > 5/3), or a pointed (3,6)-class, and glue it.
Route: run `lazy5.py` with small symmetry groups rather than the full cyclic group (the known (3,5) class on 12
points is only pointed-symmetric under rotation by 4), for m = 11..16, and `lazy4.py` with weights <= 4 and <= 5
for n = 18..28 with a longer limit. The 10-minute runs above stopped inside single solver calls, so each case
needs hours, not minutes. Any hit is a bitmask list that Lean checks by `decide`. Honest odds of a hit: low
(roughly one in ten); the small cases found nothing.

