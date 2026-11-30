# Reviews

Every review the round ran, in order. A failed model call is recorded as no vote.

## check · Gemini 4 Hydrogen

### Review of the Lead's Sketch and Artifacts

#### 1. Mathematical & Statement Audit
- **Statement fidelity (`Generic.lean`):** [Generic.lean](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/Generic.lean#L18-L29) defines `flip`, `IsGraphProperty`, and `sensitivityAt` faithfully for Turán's conjecture (all graph properties on `Fin n`, without assuming monotonicity): `IsGraphProperty f` requires invariance under `G ≃g H`, and `sensitivityAt f G` counts non-diagonal `e : Sym2 (Fin n)` with `f (flip G e) ≠ f G`.
- **Lean bridge (`Generic.lean`):** Checked lines 1–531 and typechecked `Generic.lean` with `lake env lean` (exited `0`, no output, no `sorry`). Coverage (`cover`) and sensitivity counting (`diffCount_le`) reduce `Data.Valid` to `Data.main` cleanly without enumerating all `2^C(n,2)` graphs.
- **Independent small-case checks:**
  - Running [search.py](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/search.py) confirmed `UNSAT` at `k = n - 2` and `SAT` at `k = n - 1` for `n = 3` (4 classes), `n = 4` (11 classes), `n = 5` (34 classes), `n = 6` (156 classes), and `n = 7` (1044 classes).
  - Running [dpll.py](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/dpll.py) reproduced the refutation certificates: `n = 5, k = 3` (64 nodes, 0 splits), `n = 6, k = 4` (459 nodes, 1 split, depth 1), `n = 7, k = 5` (3336 nodes, 42 splits, depth 11).
  - Note on `deep_target`: the reduction to graphs with at most `n - 2` edges is mathematically sound even for non-monotone `f` (a minimum-edge true graph `G` has all `m` edge-deletions false, forcing `m ≤ s(f, G) ≤ n - 2`). Note on `deep_route`: in [dpll.py](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/dpll.py), the 4-edge classes for `n = 6` have colexicographic representative masks `30, 75, 77, 86, 116, 1100, 1108` (largest tree sizes 41 at 3-edge rep `7` and 40 at 4-edge rep `75`), not `"masks 15 and 616"`.
- **Novelty / Dossier check:** [dossier.md](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/dossier.md) and web searches show no prior proof for `n = 6` or `n = 7` (general bounds remain `⌊n/4⌋`, `6n/17`, and `⌊n/2⌋` for large `n`; monotone case `n - 1`).

#### 2. Concrete Gaps Found (Fixable)
1. **Fails `scripts/verify.py` and repo placement (`Turan67.lean`):**
   > `"Final state: Turán's conjecture is proved in Lean for n = 6 and n = 7 (turan_six, turan_seven in work/turan-graph-property-sensitivity-conjecture/Turan67.lean)."`
   - [Turan67.lean](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/Turan67.lean) is still in `work/`, not under `LeanConjectures/` (or `LeanConjectures/Minor/` as a small-`n` partial result).
   - Searching `Turan67.lean` found **0 `-- CLAIM:` annotations** and **0 `example` declarations**, whereas [scripts/verify.py](file:///C:/Users/awsom/Projects/lean-conjectures/scripts/verify.py#L85-L93) requires `-- CLAIM: partial` above each claimed theorem and **at least 3 `example` sanity tests** when `FormalConjectures` is not imported. (Also, we did not re-run the ~10-minute `lake env lean Turan67.lean` build in this check.)
2. **Omitted `n ≤ 5` cases from the task spec:** `TABLE NOTES` asks to prove the conjecture for `n <= 5 and n = 6`, whereas `Turan67.lean` only proves `n = 6` and `n = 7`. Adding `n = 0, 1, 2` (short direct proofs) and `n = 3, 4, 5` (tiny `gen.py` certificates) covers all `n ≤ 7`.

```json
{"verdict": "fixable", "fatal_flaw": "", "plan": "1. Keep the Generic.lean bitmask/permutation-certificate architecture (already typechecks cleanly) and extend the target Lean file (placed in LeanConjectures/Minor/TuranGraphPropertySensitivity.lean unless a general bound is proved) to cover all n <= 7: direct short proofs for n = 0, 1 (vacuously nontrivial-free) and n = 2, plus gen.py certificates for n = 3, 4, 5 alongside n = 6, 7. 2. Add `-- CLAIM: partial` annotations above each claimed theorem (or a combined `turan_small` theorem) and remove/comment out trailing `#print axioms` commands. 3. Add at least 3 `example` sanity tests pinning `flip`, `IsGraphProperty`, and `sensitivityAt` (e.g., constant property has sensitivity 0, isolated-vertex property on Fin 4 has sensitivity 3 at K_{1,3} or empty graph, and a non-invariant edge test fails `IsGraphProperty`). 4. Verify the final file with `py -3.12 scripts/verify.py` (under firefighter for the ~10-minute build) so `VERIFIED` passes with only standard axioms."}
```

## faithful · fresh-claude

Review complete: the three claims are faithful special cases of Turán's conjecture (Karpas, Conjecture 1), and the label `partial` is right for all of them.

- **Statement match:** `IsGraphProperty` (same value on isomorphic graphs on the same vertex set), non-triviality (`∃ G H, f G ≠ f H`), and `sensitivity` (max over graphs of the number of unordered vertex pairs whose flip changes `f`) agree with the paper's definitions. Monotonicity is not assumed.
- **Scratch checks:** `work/review_turan_stmt.lean` compiles under `lake env lean` with no errors (one unused-variable warning). It confirms:
  - all three theorems depend only on `propext`, `Classical.choice`, `Quot.sound`;
  - the hypotheses can hold together on `Fin 6` and `Fin 7` (witness: "G is empty");
  - sensitivity is at most the number of unordered pairs (3, 15, 21 for n = 3, 6, 7), so the bound is not won by over-counting;
  - a constant function on `Fin 6` has sensitivity 0, so non-triviality is needed;
  - `flip` is an involution on a genuine pair and leaves other pairs alone.
- **Not checked:** I did not mechanically confirm an exact tight value (the paper's "has a vertex of degree n − 1" example with sensitivity n − 1), and I did not re-audit the certificate checker beyond the axiom check.
- **Caveats on scope:** in `turan_le_seven` the cases n = 0, 1 are vacuous and n = 2 is trivial; n ≤ 5 was already known to Turán, so only n = 6 and n = 7 are new. Nothing is proved for n ≥ 8.

```json
{"faithful": true, "label": "partial", "describe": "Kernel-checked proof that every non-constant graph property (monotone or not) on n ≤ 7 vertices has sensitivity at least n − 1, i.e. Turán's graph-property sensitivity conjecture for n ≤ 7 (n = 6 and n = 7 are the new cases); the conjecture for general n remains open.", "issues": "No faithfulness problems found. Definitions match Karpas arXiv:1609.05320 Conjecture 1 / Sec. 2: IsGraphProperty = same value on isomorphic graphs on the same vertex set; nontrivial = ∃ G H, f G ≠ f H; sensitivity = max over G of the number of non-diagonal unordered pairs whose flip changes f; no monotonicity assumed. Scratch file work/review_turan_stmt.lean (lake env lean, no errors, one unused-variable warning) PASSED: (1) #print axioms for turan_six, turan_seven, turan_le_seven gives only propext, Classical.choice, Quot.sound; (2) hypotheses are jointly satisfiable on Fin 6 and Fin 7 (witness 'G = ⊥'); (3) sensitivity ≤ number of non-diagonal Sym2 pairs = 3, 15, 21 for n = 3, 6, 7, so unordered pairs are counted and 5 ≤ s(f), 6 ≤ s(f) are not trivial by over-counting; (4) a constant function on Fin 6 has sensitivity 0, so the nontriviality hypothesis is needed; (5) flip is an involution on a genuine pair and leaves all other pairs unchanged; the module's own tests also give sensitivityAt('empty', ⊥) = 3 on Fin 3. NOT checked mechanically: an exact tight value (e.g. 'has a vertex of degree n−1' having sensitivity exactly n−1), and the certificate checker was not re-audited beyond the axiom check. Minor notes: in turan_le_seven the cases n = 0, 1 are vacuous (only one graph, n − 1 = 0 in ℕ) and n = 2 is trivial; n ≤ 5 was already known (Turán), so the new content is n = 6, 7. Label 'partial' is correct for all three claims: small cases only, nothing for n ≥ 8, no general bound."}
```

## faithful · Gemini 4 Hydrogen

Statement review complete for [TuranGraphPropertySensitivityConjecture.lean](file:///C:/Users/awsom/Projects/lean-conjectures/LeanConjectures/TuranGraphPropertySensitivityConjecture.lean).

- **Claim accuracy (`partial`)**: `TuranSensitivity.turan_six` (`5 ≤ sensitivity f` for `Fin 6`), `TuranSensitivity.turan_seven` (`6 ≤ sensitivity f` for `Fin 7`), and `TuranSensitivity.turan_le_seven` (`n - 1 ≤ sensitivity f` for `n ≤ 7`) are all genuine small-`n` special cases of Turán's graph-property sensitivity conjecture without assuming monotonicity.
- **Definitions & non-vacuity**: `flip`, `IsGraphProperty`, `sensitivityAt`, and `sensitivity` accurately model single-pair edge flipping on `SimpleGraph (Fin n)`, isomorphism invariance, local sensitivity (over non-diagonal `Sym2 V`), and maximum sensitivity over the nonempty finite type `SimpleGraph (Fin n)`.
- **Scratch verification**: `lake env lean work/turan-graph-property-sensitivity-conjecture/ReviewCheck.lean` (in [ReviewCheck.lean](file:///C:/Users/awsom/Projects/lean-conjectures/work/turan-graph-property-sensitivity-conjecture/ReviewCheck.lean)) passed with exit code 0 and no warnings.

```json
{"faithful": true, "label": "partial", "describe": "Proves Turan's graph property sensitivity conjecture for all (not necessarily monotone) nontrivial graph properties on n <= 7 vertices, establishing sensitivity at least n - 1 via kernel-checked isomorphism-class refutation certificates.", "issues": "None. Ran lake env lean on work/turan-graph-property-sensitivity-conjecture/ReviewCheck.lean (exit code 0): passed checks for flip (add/delete/diagonal no-op), IsGraphProperty (accepting monotone isEmptyGraph, non-monotone nonMonotoneProp, and noIsolated; rejecting G.Adj 0 1 on Fin 4), sensitivity values (0 for constant on Fin 3, 3 for isEmptyGraph 3, and tight 2 = n - 1 for noIsolated 3), and simultaneous non-vacuous instantiation of turan_six, turan_seven, and turan_le_seven on both monotone and non-monotone graph properties."}
```

## faithful-fresh · Claude Fable 5.2 (fresh session, no round context)

Review complete: the three claims are faithful special cases of Turán's conjecture (Karpas, Conjecture 1), and the label `partial` is right for all of them.

- **Statement match:** `IsGraphProperty` (same value on isomorphic graphs on the same vertex set), non-triviality (`∃ G H, f G ≠ f H`), and `sensitivity` (max over graphs of the number of unordered vertex pairs whose flip changes `f`) agree with the paper's definitions. Monotonicity is not assumed.
- **Scratch checks:** `work/review_turan_stmt.lean` compiles under `lake env lean` with no errors (one unused-variable warning). It confirms:
  - all three theorems depend only on `propext`, `Classical.choice`, `Quot.sound`;
  - the hypotheses can hold together on `Fin 6` and `Fin 7` (witness: "G is empty");
  - sensitivity is at most the number of unordered pairs (3, 15, 21 for n = 3, 6, 7), so the bound is not won by over-counting;
  - a constant function on `Fin 6` has sensitivity 0, so non-triviality is needed;
  - `flip` is an involution on a genuine pair and leaves other pairs alone.
- **Not checked:** I did not mechanically confirm an exact tight value (the paper's "has a vertex of degree n − 1" example with sensitivity n − 1), and I did not re-audit the certificate checker beyond the axiom check.
- **Caveats on scope:** in `turan_le_seven` the cases n = 0, 1 are vacuous and n = 2 is trivial; n ≤ 5 was already known to Turán, so only n = 6 and n = 7 are new. Nothing is proved for n ≥ 8.

```json
{"faithful": true, "label": "partial", "describe": "Kernel-checked proof that every non-constant graph property (monotone or not) on n ≤ 7 vertices has sensitivity at least n − 1, i.e. Turán's graph-property sensitivity conjecture for n ≤ 7 (n = 6 and n = 7 are the new cases); the conjecture for general n remains open.", "issues": "No faithfulness problems found. Definitions match Karpas arXiv:1609.05320 Conjecture 1 / Sec. 2: IsGraphProperty = same value on isomorphic graphs on the same vertex set; nontrivial = ∃ G H, f G ≠ f H; sensitivity = max over G of the number of non-diagonal unordered pairs whose flip changes f; no monotonicity assumed. Scratch file work/review_turan_stmt.lean (lake env lean, no errors, one unused-variable warning) PASSED: (1) #print axioms for turan_six, turan_seven, turan_le_seven gives only propext, Classical.choice, Quot.sound; (2) hypotheses are jointly satisfiable on Fin 6 and Fin 7 (witness 'G = ⊥'); (3) sensitivity ≤ number of non-diagonal Sym2 pairs = 3, 15, 21 for n = 3, 6, 7, so unordered pairs are counted and 5 ≤ s(f), 6 ≤ s(f) are not trivial by over-counting; (4) a constant function on Fin 6 has sensitivity 0, so the nontriviality hypothesis is needed; (5) flip is an involution on a genuine pair and leaves all other pairs unchanged; the module's own tests also give sensitivityAt('empty', ⊥) = 3 on Fin 3. NOT checked mechanically: an exact tight value (e.g. 'has a vertex of degree n−1' having sensitivity exactly n−1), and the certificate checker was not re-audited beyond the axiom check. Minor notes: in turan_le_seven the cases n = 0, 1 are vacuous (only one graph, n − 1 = 0 in ℕ) and n = 2 is trivial; n ≤ 5 was already known (Turán), so the new content is n = 6, 7. Label 'partial' is correct for all three claims: small cases only, nothing for n ≥ 8, no general bound."}
```
