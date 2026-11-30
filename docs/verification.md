# Verification

Set up once: install [elan](https://github.com/leanprover/elan), then from the repository root run `lake exe cache get` (downloads the Mathlib build; never builds Mathlib from source).

Each result is checked by one command, which builds it, rejects `sorry`/`admit`/new axioms/`native_decide`, prints the axioms, and kernel-checks the statement where formal-conjectures states it:

## Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2)

```sh
py -3.12 scripts/verify.py LeanConjectures/PluralityProblemWithThreeColours.lean
```
Records: [proof](../results/plurality-problem-with-three-colours/PROOF.md) · [reviews](../results/plurality-problem-with-three-colours/REVIEW.md) · [prior-art audit](../results/plurality-problem-with-three-colours/PRIOR_AUDIT.md)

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

