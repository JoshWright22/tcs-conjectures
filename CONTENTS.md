# Contents

Every problem this repository has worked on, with what was found. Generated from [TABLE.md](TABLE.md) after each round.

## Results

- none yet

## Minor results and stepping stones (not published)

Lean-verified, but judged below the importance bar (a fresh judge scores each result 1-10; 7 is the bar) (Josh: "im only looking for important results"). Kept as evidence toward the general problem, which stays open in the queue.

- [Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2)](results/minor/plurality-problem-with-three-colours/)

## Prior work found (not counted as new results)

- [Recursive teaching dimension: a class with RTD/VCD > 5/3, or VCD = 2 with RTD = 4](results/recursive-teaching-dimension/) · [details](results/recursive-teaching-dimension/) our Lean partial result; prior work: https://jmlr.org/papers/volume15/doliwa14a/doliwa14a.pdf
- [No-clash teaching dimension: is NCTD(C) ≤ VCD(C) for all finite classes?](TABLE.md) · Ideosphere nct-vcd-census (Sept 2026, https://ideosphere.ai/papers/nct-vcd-census): exhaustive census of all classes on 5 points (NCTD ≤ VCD), Warmuth class refutes Lemma 2 of the withdrawn Liu–Li proof (arXiv 2603.23561
- [WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G)](results/wowii-conj-84/) · [details](results/wowii-conj-84/) our Lean partial (δ≥2, rad≤3, diam≥2rad−1); prior work: open-math-agents PR #3709 claims the full conjecture in Lean (11/27); easy cases already in other Lean repos

## Skipped before any proof work

- LPT on six uniform machines: is the Gonzalez–Ibarra–Sahni lower bound the exact worst-case ratio? · skip (minor) · Abstract opened. General ratio is only known in [1.54, 1.577] (Kovács 2010). First result: an instance with 6 machines whose LPT ratio exceeds the 1977 bound (L
- Relevant variables of a degree-4 Boolean function: is the maximum 22? · skip (minor) · Referee-style target: formalize or refute the claimed proof
- Magic numbers over a binary alphabet (NFA to DFA blow-up sizes) · skip (minor) · Weak check: nothing after 2015 found either way. Find the largest n already exhausted first
- Tape merge optimality beyond n = 1.52m: exact minimum-comparison merging M(m, n) for the smallest open pair · skip (minor) · Abstract opened: tape merge is optimal for n ≤ 1.52m and Knuth's adversary method cannot reach 1.8m. First result: exact M(m, n) for one pair outside Knuth's ta
- Černý conjecture for all automata with n ≤ 4 or 5 states, in Lean · skip (minor) · Label "known result, first Lean proof". Worth doing once because it builds the automata library for rows 2, 3, 12, 13
- Data selection for regression: exact ratio for d < n < 2d · skip (minor) · Smallest open cell appears to be (4,5); confirm against https://arxiv.org/abs/2610.00101 whose normalization differs
- Avoidable palindrome patterns: is every one 4-avoidable? (largest index between 4 and 16) · skip (minor) · Weak check. First result: lower the upper bound 16, or 4-avoidability of one more pattern class
- Merging a given state with another in O(n) letters (Conj. 6) · skip (minor) · A family above 4n/3 by a linear term is the first target
- Online makespan minimization on four identical machines: competitive ratio between sqrt(3) and 26/15 · skip (minor) · Weak check; read 2611.10440 first for its exact new bound. First result: a rational lower bound above Janke's, as a checkable game tree
- WOWII Conj. 199: tree(G) − 2 ≤ κ(G) ⇒ Hamiltonian path · skip (minor) · 
- Avoid-or-compress word length at defect six (Problem 4) · skip (minor) · Exact statement taken from [g]; read 2610.39833 before starting
- MULTIFIT on uniform machines: worst-case ratio between 1.341 and 1.382 (Chen conjectures 1.366) · skip (minor) · Weak check: search summaries only, the DOI was not opened and the 1.341 figure needs confirming. First result: an instance with ratio above 1.341, or above 1.36
- Bounded occurrence k-SAT threshold f(5): is every (5,6)-CNF satisfiable? (f(5) between 5 and 7) · skip (minor) · renown: Med: Tovey 1984 and Kratochvil-Savicky-Tuza 1993 threshold, used in every bounded-occurrence SAT hardness proof; asymptotics by Gebauer-Szabo-Tardos (Lo
- Online bin stretching on three bins: stretching factor between 112/82 and 11/8 · skip (minor) · Weak check; nothing found after 2024. First result: an adversary tree giving a lower bound above 112/82 on a finer item-size grid
- WOWII Conj. 133: path(G) ≥ rad(G) + l(G)^{cC4(G)} · skip (minor) · the non-C4-free half alone is a partial result
- Balister–Győri–Schelp prescribed-difference matchings · skip (minor) · 
- Post correspondence problem, 3 tiles of width at most 4: the last unresolved instances · skip (minor) · Weak check: one source says all but 13 settled, another says most. First result: settle one named remaining instance
- Tournament equilibrium set: smallest counterexample to Schwartz's conjecture (between 15 and 24 vertices) · skip (minor) · renown: Med: Schwartz's conjecture (1990) was the central open problem on tournament solutions for 20 years; disproof by Brandt, Chudnovsky, Kim, Liu, Norin, Sc
- WOWII Conj. 40: f(G) ≥ ⌈(p(G)+b(G)+1)/2⌉ · skip (minor) · 
- Selecting the 8th smallest of 16 elements: 28 or 29 comparisons? · skip (minor) · Weak check. The EPOCH agent (arXiv 2610.06986) works on this table. Also open: n = 17, ranks 6 to 9
- Deterministic list update, uniform cost: ratio between 3 and 3.3904 · skip (minor) · Weak check
- EFX for four agents and ten goods · skip (minor) · Crowded
- Exact quantum query complexity of EXACT_{k,l}^n: is it max(n-k, l) - 1 when l - k >= 2? · skip (minor) · Weak check; versions of 2303.10935 differ on scope, read v5 first. First result: one small unresolved (n,k,l) with an explicit exact algorithm
- Preemptive greedy for FIFO buffer management: ratio between 1 + 1/√2 ≈ 1.707 and √3 ≈ 1.732 · skip (minor) · Abstract of 2604.26349 opened: √3 is still the best known guarantee in 2026. First result: a packet sequence on a small buffer where the preemptive greedy algor
- More than 268 stable matchings with 8 men and 8 women · skip (minor) · Already row 23 of TABLE.md
- Quint-Shubik bound for 6x6 bimatrix games: more than 75 Nash equilibria (upper bound 111) · skip (minor) · renown: Med: Quint-Shubik conjecture (1997), refuted by von Stengel (1999) with the 6x6 game; Handbook of Game Theory vol. 3 ch. 45; the 5x5 case was closed in 
- Circuit size of MOD3 on 6 inputs (Knuth's formula 3n − 5 − [(n+r) ≡ 0 mod 3]) · skip (minor) · Weak check. Only publishable under the `computational` label unless the UNSAT proof is small
- Is there a 7-variable Boolean function needing 8 AND gates? · skip (minor) · Weak check
- Polynomial-time Bayes–Nash equilibrium in Bayesian simple security games · skip (minor) · Posed Oct 2026, so little prior work
- Instance-optimal identity testing: a computable functional within constant factors (Q1) · skip (minor) · [g] reports a blog claim on its Q3 only
- Overparametrization needed for alternating least squares in tensor decomposition · skip (minor) · Weak check
- Disjoint Golomb rulers: new exact values of H(I,J) · skip (minor) · tried 2026-11-29: no sketch came back
- EFX for three agents and nine additive chores · skip (already solved) · Anonymous, 'Nine chores for three agents', Zenodo 10.5281/zenodo.23234194 (v1.1.0-candidate, 8 Oct 2026; repo ipitchford/efx-nine-chores) - unrefereed computer-
- Avoiding threshold of synchronizing automata: always at most 2n−2? (Conj. 2) · skip (others on it) · crowd check 2026-11-29: 2 other repos: elder-plinius/V3R1T4S, the-omega-institute/trureturing
- Multiplicative persistence ≤ 11 · skip (others on it) · crowd check 2026-11-29: 3 other repos: TheAlgorithms/JavaScript, jfairfaxball-348/Homology-Homotopy-and-Applications, lefttosolve2/open-math-agents
- Latin square of order 11 has a transversal · skip (others on it) · crowd check 2026-11-29: 9 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, competemath/emissary-archangel, flatland-association/
- Burning number conjecture · skip (others on it) · crowd check 2026-11-29: 4 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, lefttosolve2/open-math-agents, thisisanameforsure/ope
- Erdős 1082 (i): n points, no three collinear, ≥ ⌊n/2⌋ distances · skip (others on it) · crowd check 2026-11-29: 4 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, conjectures-io/conjectures-tasks, lefttosolve2/open-m
- Subprime Fibonacci: every sequence enters a cycle · skip (others on it) · crowd check 2026-11-29: 2 other repos: lefttosolve2/open-math-agents, thisisanameforsure/open_proof_network_graph
- Curling number conjecture (Chaffin–Sloane) · skip (others on it) · crowd check 2026-11-29: 7 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, leanprover/lean-eval-generator, lefttosolve2/open-mat
- Kurepa's conjecture (!n ≢ 0 mod n) · skip (others on it) · crowd check 2026-11-29: 7 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, competemath/emissary-archangel, lefttosolve2/open-mat
- Dean's conjecture, k = 5 · skip (others on it) · crowd check 2026-11-29: 4 other repos: 0thernes/unsolved-mathematics, competemath/emissary-archangel, lefttosolve2/open-math-agents, paulklemstine/Lean
- Kourovka 20.51: odd-order non-abelian group with exactly t classes, every odd t > 3 · skip (others on it) · crowd check 2026-11-29: 3 other repos: 555tery/quandle-orbit-series, lefttosolve2/open-math-agents, thisisanameforsure/open_proof_network_graph
- Erdős 203: m coprime to 6 with no prime 2^k3^l m + 1 · skip (others on it) · crowd check 2026-11-29: 5 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, kavanaghpatrick/aristotle-math-problems, lefttosolve2
- Equational theories 677 ⇒ 255 in finite magmas · skip (others on it) · crowd check 2026-11-29: 4 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, competemath/emissary-archangel, lefttosolve2/open-mat
- ArithmeticSumS conj. 4.1: S(k) > k for primes k > 5 · skip (others on it) · crowd check 2026-11-29: 2 other repos: competemath/emissary-archangel, lefttosolve2/open-math-agents
- Tan-arctan sum not an integer for n ≥ 5 (Amdeberhan–Medina–Moll) · skip (others on it) · crowd check 2026-11-29: 3 other repos: competemath/emissary-archangel, lefttosolve2/open-math-agents, thisisanameforsure/open_proof_network_graph; formal-conjec
- MathOverflow 339137: factors of a 0-1 polynomial with nonneg coefficients are 0-1 · skip (others on it) · crowd check 2026-11-29: 4 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, leemiracle/work4ai, lefttosolve2/open-math-agents; fo
- OEIS A217785 conj. 4: s_n(x) reducible mod every prime ⇔ n = 8k(k+1) · skip (others on it) · crowd check 2026-11-29: 2 other repos: epoch-research/LeanOpenProblems-results, lefttosolve2/open-math-agents
- OEIS A182126: a(n) = b·c for n > 61 (prime gaps) · skip (others on it) · crowd check 2026-11-29: 2 other repos: epoch-research/LeanOpenProblems-results, lefttosolve2/open-math-agents
- TxGraffiti Conj. 3: i(G) ≤ μ*(G) for r-regular G · skip (others on it) · crowd check 2026-11-29: 1 other repos: lefttosolve2/open-math-agents; formal-conjectures PR: open https://github.com/google-deepmind/formal-conjectures/pull/863
- OEIS A108569: all terms after the first are even · skip (others on it) · crowd check 2026-11-29: 1 other repos: lefttosolve2/open-math-agents; formal-conjectures PR: open https://github.com/google-deepmind/formal-conjectures/pull/764
- OEIS A135508: a(p−1) = p for primes p with p−2 not prime · skip (others on it) · crowd check 2026-11-29: 3 other repos: epoch-research/LeanOpenProblems-results, lefttosolve2/open-math-agents, umaia1234/agentic-conjectures
- Fonollosa min-modulus conjecture · skip (others on it) · crowd check 2026-11-29: 4 other repos: Aperturesurvivor/irdcs-three-hits, competemath/emissary-archangel, lefttosolve2/open-math-agents, ndesmo/leaning; formal-
- Integral box uniqueness (Rotgé–Tenenbaum) · skip (others on it) · crowd check 2026-11-29: formal-conjectures PR: open https://github.com/google-deepmind/formal-conjectures/pull/8687 feat(Arxiv/2602.02349): disprove minimum_sur
- WOWII Conj. 72: tree(G) ≥ ⌈ecc_avg(G) + max l(v)/3⌉ · skip (others on it) · crowd check 2026-11-29: 2 other repos: lefttosolve2/open-math-agents, umaia1234/agentic-conjectures; formal-conjectures PR: open https://github.com/google-deepm
- WOWII Conj. 189: max distEven ≤ 1 + σ(G) ⇒ Hamiltonian path · skip (others on it) · crowd check 2026-11-29: 2 other repos: lefttosolve2/open-math-agents, umaia1234/agentic-conjectures
- Separating words: close the gap between Ω(log n) and Õ(n^{1/3}) states · skip (others on it) · crowd check 2026-11-29: 2 other repos: lefttosolve2/open-math-agents, typst/typst
- Monochromatic quantum graphs with N = 8 vertices and D = 3 colours · skip (others on it) · crowd check 2026-11-29: 6 other repos: bespokelabsai/conjecture-bench, bespokelabsai/conjecture-bench-old, competemath/emissary-archangel, google-deepmind/alpha
- Catch-Up: draw under optimal play when N(N+1)/2 is even · skip (others on it) · crowd check 2026-11-29: 3 other repos: lefttosolve2/open-math-agents, ndesmo/leaning, umaia1234/agentic-conjectures
- Karmarkar–Karp differencing on three machines: exact worst-case ratio between 7/6 and 11/9 · skip (already solved) · Baliga, Xie, Byju, 'The worst case of the Karmarkar-Karp differencing method is 7/6 for three parts and 11/9 for four' (Zenodo, 7 Nov 2026, v1.1; computer-assis
- Fourier min-entropy/influence constant: a Boolean function with ratio above 128/45 · skip (already solved) · Zhaole Li and Deng Tang, 'A note on the FMEI of the Boolean functions in the Generalized Maiorana-McFarland construction', Discrete Applied Mathematics 387 (202
- Greedy superstring: exact worst-case ratio for strings of length 4 and of length 5 · skip (others on it) · crowd check 2026-11-29: 4 other repos: Asit-Kumar-Mohapatra/Design-and-Analysis-of-Algorithm-DAA-Assignments-2026, buberlo/veriscs, facebookresearch/atlas-lean,
- Three-state rendezvous time in synchronizing automata: linear, with worst case ⌊4n/3⌋? (Conj. 11, k = 3) · skip (others on it) · crowd check 2026-11-29: 2 other repos: VladimirReshetnikov/ProveIt, elder-plinius/V3R1T4S
