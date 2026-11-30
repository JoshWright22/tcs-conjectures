# WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G)

**Status:** prior work found (our Lean partial result is not counted as new) · **Source:** Graffiti WOWII · **Field:** graph theory

> **Note:** a later search found this may already be known: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3709. Superseded. Based on search-result summaries only (pages not read directly): open-math-agents PR #3709 (merged 2026-11-27, accepted by that repo's Lean checker, statement review pending) targets the full formal-conjectures statement conjecture84; PR #7549 there covers the delta=1 case we left open. Independently, Gebendorfer's written proof (formal-conjectures issue #7663, dated 2026-10-28) shows tree(G) >= 2 rad(G) for graphs with a cut vertex, which covers delta=1. Our easy cases (delta>=2, small radius) are also already in Lean in boss-da-bot/open-math and ramankrishna/verified-algorithms, and delta>=2 follows from Erdos-Saks-Sos 1986. WOWII and formal-conjectures still tag it open; nothing peer-reviewed. Not queried directly: DataCite, GitHub code search, solved-conjectures repo, Omega tracker, Principia Math, Mathlib.

## What was proved

For a connected finite simple graph G, the WOWII Conjecture 84 inequality tree(G) ≥ 2·rad(G)/δ(G) is proved in Lean whenever δ(G) ≥ 2, or rad(G) ≤ 3, or diam(G) ≥ 2·rad(G) − 1 (which includes all trees); the case δ(G) = 1, rad(G) ≥ 4, diam(G) < 2·rad(G) − 1 remains open.

Lean file: [`WowiiConj84.lean`](WowiiConj84.lean) (also built as `LeanConjectures.WowiiConj84`).
Records: [written proof](PROOF.md) · [reviews](REVIEW.md) · [prior-art audit](PRIOR_AUDIT.md).
Formal statement: `FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean` in google-deepmind/formal-conjectures at `d0fda09`.

## How it was checked

- ✅ no sorry/admit/axiom/native_decide
- ✅ has at least one CLAIM
- ✅ compiles (lake build)
- ✅ axioms only propext/Classical.choice/Quot.sound
- Independent statement review (Claude Fable 5.2): faithful. No faithfulness issues. Statement is the formal-conjectures conjecture84 (identical binders, hypotheses, conclusion) plus one extra disjunctive hypothesis hcase; no new definitions. Scratch file work/wowii-conj-84/ReviewFable.lean, run with lake env lean, all passed: axioms are only propext/Classical.choice/Quot.sound; partial statement follows in one line from FC conjecture84; minDegree of K2/K3/K4 = 1/2/3 by decide; radius.toNat of K2, K3 = 1; diam K3 = 1; largestInducedTreeSize K3 ≤ 2 (triangle is a cycle); hypotheses hold together on K2 (δ=1, rad≤3 branch, giving tree(K2)=2, bound tight) and on K3 (δ≥2 branch). Nothing failed. Not tested: third disjunct (2·rad−1 ≤ diam) not instantiated on its own concrete graph; source checked only against the verbatim WOWII statement quoted in the FC file. Remaining open case is non-empty by hand (C8 plus a pendant vertex: δ=1, rad=4, diam=5), so label must stay partial. Note: the δ≥2 branch is easy (rad ≤ diam < tree); the substance is δ=1 with rad ≤ 3 or diam ≥ 2·rad−1.

Reproduce: `lake exe cache get && py -3.12 scripts/verify.py LeanConjectures/WowiiConj84.lean`

## Who did what

Plan picked in the crosscheck: Gemini 4 Hydrogen. Lean proof: Gemini 4 Hydrogen.
- Claude Fable 5.2: faithful, novelty

## Why we believe it was open

- (none confirmed)

open check done in the first round

Round log date: 2026-11-29.
