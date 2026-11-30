# Verification

Set up once: install [elan](https://github.com/leanprover/elan), then from the repository root run `lake exe cache get` (downloads the Mathlib build; never builds Mathlib from source).

Each result is checked by one command, which builds it, rejects `sorry`/`admit`/new axioms/`native_decide`, prints the axioms, and kernel-checks the statement where formal-conjectures states it:

## Turan graph property sensitivity conjecture: every nontrivial graph property on n vertices has sensitivity at least n - 1, for n up to 6 or 7

```sh
py -3.12 scripts/verify.py LeanConjectures/TuranGraphPropertySensitivityConjecture.lean
```
Records: [proof](../results/turan-graph-property-sensitivity-conjecture/PROOF.md) · [reviews](../results/turan-graph-property-sensitivity-conjecture/REVIEW.md) · [prior-art audit](../results/turan-graph-property-sensitivity-conjecture/PRIOR_AUDIT.md)

## Recursive teaching dimension: a class with RTD/VCD > 5/3, or VCD = 2 with RTD = 4

```sh
py -3.12 scripts/verify.py LeanConjectures/RecursiveTeachingDimension.lean
```
Records: [proof](../results/recursive-teaching-dimension/PROOF.md) · [reviews](../results/recursive-teaching-dimension/REVIEW.md) · [prior-art audit](../results/recursive-teaching-dimension/PRIOR_AUDIT.md)

## WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G)

```sh
py -3.12 scripts/verify.py LeanConjectures/WowiiConj84.lean
```
Records: [proof](../results/wowii-conj-84/PROOF.md) · [reviews](../results/wowii-conj-84/REVIEW.md) · [prior-art audit](../results/wowii-conj-84/PRIOR_AUDIT.md)

