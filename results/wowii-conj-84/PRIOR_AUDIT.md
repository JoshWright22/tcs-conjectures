# Prior-art audit

What was searched before and after the proof. A clean search is not a priority claim: unindexed and private work can exist.

## open check · GPT-6.2 Astra

**WOWII Conjecture 84 appears open as of November 29, 2026.** The public Lean entry records Graffiti’s status `O`, states the inequality with minimum degree, and leaves the theorem as `sorry`. I found no published proof or counterexample for that exact statement. The original UHD listing timed out and Google Scholar blocked the query, so the current status is provisional. [Formal Conjectures entry](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean)

An independent 2026 paper proves three WOWII conjectures about the same largest-induced-tree parameter. Its degree bound uses **girth and second-smallest degree**. The paper identifies its results as Conjectures 141–143. [arXiv paper](https://arxiv.org/abs/2608.01396)

{"open":true,"solved_by":"","sources":["https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean","https://arxiv.org/abs/2608.01396"],"partial_known":"The standard induced diametral-path bound covers minimum degree at least 2. The remaining case is minimum degree 1.","note":"Provisional open classification. The formal entry records status O, and the literature search found no resolution of the exact inequality."}

## novelty check · Claude Fable 5.2

Novelty check is done: the result is already known, and it has been superseded by claimed proofs of the full conjecture. I could only read search-result summaries of the pages below, not the pages themselves (shell fetches were blocked and the pace check allowed no sub-agents), so the details are unconfirmed.

**What already exists**

- **Full conjecture, Lean-checked (Nov 27, 2026):** in `GuillaumeBAUD-coder/open-math-agents`, PR #3709 targets the exact formal-conjectures statement `WrittenOnTheWallII.GraphConjecture84.conjecture84`. It is listed as merged and accepted by that repo's Lean checker, pending a maintainer check that the statement matches the original problem.
- **The case we left open, Lean-checked:** PR #7549 in the same repo (the `.R1.H1` target) is described as proving the minimum-degree-one case, also merged and checker-accepted on Nov 27.
- **Written proof of the hard case (dated Oct 28, 2026):** formal-conjectures issue #7663 cites Jonas Gebendorfer's paper "Induced trees in graphs with a cut vertex: A proof of Written on the Wall II, Conjecture 84". Its main theorem is tree(G) ≥ 2·rad(G) whenever G has a cut vertex. A graph with δ = 1 on at least 3 vertices has a cut vertex, so this covers our whole open case.
- **Another full-resolution claim:** formal-conjectures PR #7669 by ommehta0022 (open → solved), with a companion repo and OSF registration. The search summary flagged its δ = 1 step as unverified, so I would not lean on it.
- **Our easy cases, already public in Lean:** `boss-da-bot/open-math` proves the inequality under "δ ≠ 1 or rad ≤ 2", and `ramankrishna/verified-algorithms` proves δ ≥ 2.
- **Classical background:** Erdős–Saks–Sós (1986, proof credited to Chung) gives an induced path on 2·rad − 1 vertices. That makes δ ≥ 2 immediate and leaves the conjecture exactly one vertex short when δ = 1.

**What I found no sign of**

- DeLaViña's WOWII list still shows Conjecture 84 as open, and the formal-conjectures file is still tagged `research open`.
- arXiv 2608.01396 (Conjectures 141–143) makes no claim on 84.
- I found no peer-reviewed publication of any of the above.

**Not checked**

DataCite/Zenodo/figshare, GitHub code search, the solved-conjectures repo, the Omega Institute tracker, Principia Math, Mathlib, and the formal-conjectures git history were not queried directly. The web searches surfaced the two OSF registrations but nothing from the others.

Recommendation: do not publish this as a new partial result; mark WOWII 84 as resolved elsewhere and withdraw it from the table.

Sources:
- [open-math-agents PR #3709](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3709)
- [open-math-agents PR #7549](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7549)
- [formal-conjectures issue #7663](https://github.com/google-deepmind/formal-conjectures/issues/7663)
- [formal-conjectures PR #7669](https://github.com/google-deepmind/formal-conjectures/pull/7669)
- [ommehta0022/conjecture84-resolution](https://github.com/ommehta0022/conjecture84-resolution)
- [OSF 9rxs7](https://osf.io/9rxs7/overview)
- [boss-da-bot/open-math](https://github.com/boss-da-bot/open-math)
- [ramankrishna/verified-algorithms](https://github.com/ramankrishna/verified-algorithms)
- [Erdős–Saks–Sós 1986](https://static.renyi.hu/~p_erdos/1986-08.pdf)
- [arXiv 2608.01396](https://arxiv.org/pdf/2608.01396)
- [WOWII list](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html)

```json
{"known": true, "where": "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3709", "note": "Superseded. Based on search-result summaries only (pages not read directly): open-math-agents PR #3709 (merged 2026-11-27, accepted by that repo's Lean checker, statement review pending) targets the full formal-conjectures statement conjecture84; PR #7549 there covers the delta=1 case we left open. Independently, Gebendorfer's written proof (formal-conjectures issue #7663, dated 2026-10-28) shows tree(G) >= 2 rad(G) for graphs with a cut vertex, which covers delta=1. Our easy cases (delta>=2, small radius) are also already in Lean in boss-da-bot/open-math and ramankrishna/verified-algorithms, and delta>=2 follows from Erdos-Saks-Sos 1986. WOWII and formal-conjectures still tag it open; nothing peer-reviewed. Not queried directly: DataCite, GitHub code search, solved-conjectures repo, Omega tracker, Principia Math, Mathlib."}
```
