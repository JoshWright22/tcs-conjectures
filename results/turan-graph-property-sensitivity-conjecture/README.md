# Turan graph property sensitivity conjecture: every nontrivial graph property on n vertices has sensitivity at least n - 1, for n up to 6 or 7

**Status:** partial · **Source:** Karpas, Lower bounds for sensitivity of graph properties, https://arxiv.org/abs/1609.05320 (conjecture: Turan 1984, The critical complexity of graph properties, IPL 18) · **Field:** Boolean function complexity

## What was proved

Kernel-checked proof that every non-constant graph property (monotone or not) on n ≤ 7 vertices has sensitivity at least n − 1, i.e. Turán's graph-property sensitivity conjecture for n ≤ 7 (n = 6 and n = 7 are the new cases); the conjecture for general n remains open.

Lean file: [`TuranGraphPropertySensitivityConjecture.lean`](TuranGraphPropertySensitivityConjecture.lean) (also built as `LeanConjectures.TuranGraphPropertySensitivityConjecture`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `ours` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

- ✅ no sorry/admit/axiom/native_decide
- ✅ has at least one CLAIM
- ✅ at least 3 `example` sanity tests for our own definitions
- ✅ compiles (lake build)
- ✅ axioms only propext/Classical.choice/Quot.sound
- Independent statement review (Gemini 4 Hydrogen + Claude Fable 5.2 (fresh session, no context)): faithful. Gemini 4 Hydrogen: None. Ran lake env lean on work/turan-graph-property-sensitivity-conjecture/ReviewCheck.lean (exit code 0): passed checks for flip (add/delete/diagonal no-op), IsGraphProperty (accepting monotone isEmptyGraph, non-monotone nonMonotoneProp, and noIsolated; rejecting G.Adj 0 1 on Fin 4), sensitivity values (0 for constant on Fin 3, 3 for isEmptyGraph 3, and tight 2 = n - 1 for noIsolated 3), and simultaneous non-vacuous instantiation of turan_six, turan_seven, and turan_le_seven on both monotone and non-monotone graph properties. | Claude Fable 5.2: No faithfulness problems found. Definitions match Karpas arXiv:1609.05320 Conjecture 1 / Sec. 2: IsGraphProperty = same value on isomorphic graphs on the same vertex set; nontrivial = ∃ G H, f G ≠ f H; sensitivity = max over G of the number of non-diagonal unordered pairs whose flip changes f; no monotonicity assumed. Scratch file work/review_turan_stmt.lean (lake env lean, no errors, one unused-variable warning) PASSED: (1) #print axioms for turan_six, turan_seven, turan_le_seven gives only propext, Classical.choice, Quot.sound; (2) hypotheses are jointly satisfiable on Fin 6 and Fin 7 (witness 'G = ⊥'); (3) sensitivity ≤ number of non-diagonal Sym2 pairs = 3, 15, 21 for n = 3, 6, 7, so unordered pairs are counted and 5 ≤ s(f), 6 ≤ s(f) are not trivial by over-counting; (4) a constant function on Fin 6 has sensitivity 0, so the nontriviality hypothesis is needed; (5) flip is an involution on a genuine pair and leaves all other pairs unchanged; the module's own tests also give sensitivityAt('empty', ⊥) = 3 on Fin 3. NOT checked mechanically: an exact tight value (e.g. 'has a vertex of degree n−1' having sensitivity exactly n−1), and the certificate checker was not re-audited beyond the axiom check. Minor notes: in turan_le_seven the cases n = 0, 1 are vacuous (only one graph, n − 1 = 0 in ℕ) and n = 2 is trivial; n ≤ 5 was already known (Turán), so the new content is n = 6, 7. Label 'partial' is correct for all three claims: small cases only, nothing for n ≥ 8, no general bound.

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py LeanConjectures/TuranGraphPropertySensitivityConjecture.lean`

## Who did what

Plan picked in the crosscheck: Claude Fable 5.2. Lean proof: Claude Fable 5.2.
- Claude Fable 5.2: open, sketch, formalize1, faithful-fresh, novelty
- Gemini 4 Hydrogen: check, faithful

## Why we believe it was open

- https://arxiv.org/abs/1609.05320
- https://arxiv.org/abs/1608.06724

General conjecture open; n <= 5 is NOT new (reported verified in Turan's 1984 paper), so only n = 6 or 7 would be a new case; no prior n = 6 verification or Lean formalization found.

Round log date: 2026-11-30.
