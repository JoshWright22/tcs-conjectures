# Candidate problems

Ranked by how likely the models are to settle the problem (or a clearly stated special case) **and** get Lean to check it.
The loop works the top row whose status is `queued`, then re-ranks from what it learned.

- **chance**: Low / Med / High with the reason. These are judgments, not probabilities.
- **Lean statement**: `FC` = stated in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (pinned commit `d0fda09`); our proofs are checked against that exact statement. `ours` = we write the statement and an independent model checks it is faithful.
- **status**: `queued`, `working`, `verified`, `partial`, `counterexample`, `failed (n tries)`, `skip (already solved)`.
- Openness is re-checked against two sources (the original source and the formal-conjectures tag, plus a literature search) at the start of each round.

<!-- TABLE START: the loop reads and rewrites the rows between these markers. Keep one row per line. -->
| rank | problem | source | field | Lean statement | chance | status | models tried | notes |
| ---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | WOWII Conj. 199: tree(G) − 2 ≤ κ(G) ⇒ Hamiltonian path | Graffiti WOWII | graph theory | FC `WrittenOnTheWallII/GraphConjecture199.lean` | Med: Graffiti Hamiltonicity guesses are often false on a mid-size graph; a counterexample is checkable by `decide` | working |  |  |
| 2 | WOWII Conj. 189: max distEven ≤ 1 + σ(G) ⇒ Hamiltonian path | Graffiti WOWII | graph theory | FC `WrittenOnTheWallII/GraphConjecture189.lean` | Med: same shape as 199; counterexample search is cheap | queued |  |  |
| 3 | WOWII Conj. 133: path(G) ≥ rad(G) + l(G)^{cC4(G)} | Graffiti WOWII | graph theory | FC `WrittenOnTheWallII/GraphConjecture133.lean` | Med: for non-C4-free graphs it reduces to path ≥ rad + 1, a classical-style bound | queued |  | the non-C4-free half alone is a partial result |
| 4 | WOWII Conj. 40: f(G) ≥ ⌈(p(G)+b(G)+1)/2⌉ | Graffiti WOWII | graph theory | FC `WrittenOnTheWallII/GraphConjecture40.lean` | Med: induced forest vs path cover + bipartite; trees and cycles are easy cases | queued |  |  |
| 5 | WOWII Conj. 72: tree(G) ≥ ⌈ecc_avg(G) + max l(v)/3⌉ | Graffiti WOWII | graph theory | FC `WrittenOnTheWallII/GraphConjecture72.lean` | Med: inequality between computable invariants; search first | queued |  |  |
| 6 | Integral box uniqueness (Rotgé–Tenenbaum) | arXiv 2602.02349 | number theory | FC `Arxiv/2602.02349/IntegralBoxUniqueness.lean` | Med: the statement is decidable per (n,k), so a counterexample is a `decide` proof; none for k=3, n<3000 or k=4, n<800 in our quick search | queued |  | search bigger n and k first; a proof for k=2 is trivial, k=3 is the real case |
| 7 | Fonollosa min-modulus conjecture | arXiv 2607.08366 | combinatorics | FC `Arxiv/2607.08366/MinModulus.lean` | Med: brand-new (2026), little prior work; small n are finite checks | queued |  | small-n cases by `decide` give partial results |
| 8 | Balister–Győri–Schelp prescribed-difference matchings | arXiv 2607.08630 | combinatorics | FC `Arxiv/2607.08630/BalisterGyoriSchelp.lean` | Med: algebraic over F₂^s; s = 2, 3, 4 are finite checks, an induction on s may exist | queued |  |  |
| 9 | Catch-Up game: draw when T_N is even | Isaksen et al. (Paper) | combinatorial games | FC `Paper/CatchUpConjecture.lean` | Med: explicit strategy-stealing / pairing strategies are within reach of a careful search | queued |  |  |
| 10 | OEIS A135508: a(p−1) = p for primes p with p−2 not prime | OEIS (2025) | number theory | FC `OEIS/135508.lean` | Med: recent amateur conjecture about an explicit sequence; often provable directly from the definition | queued |  |  |
| 11 | OEIS A108569: all terms after the first are even | OEIS | number theory | FC `OEIS/108569.lean` | Med: parity statements about explicit sequences are often elementary | queued |  |  |
| 12 | TxGraffiti Conj. 3: i(G) ≤ μ*(G) for r-regular G | arXiv 2507.17780 | graph theory | FC `Arxiv/2507.17780/3.lean` | Med: machine-generated inequality; these are often false on a small graph or yield to a short matching argument | queued |  | Disproved by an explicit counterexample in the djma July 23, 2026 draft, with additional counterexamples documented by Hirotada Iwane. https://raw.githubusercontent.com/djma/TxGraffiti-conjecture3-counterexample/main/counterexample_note.md |
| 13 | OEIS A182126: a(n) = b·c for n > 61 (prime gaps) | OEIS | number theory | FC `OEIS/182126.lean` (conjecture2) | Low-Med: depends on prime-gap behaviour; may reduce to an identity | queued |  |  |
| 14 | OEIS A217785 conj. 4: s_n(x) reducible mod every prime ⇔ n = 8k(k+1) | OEIS (Z.-W. Sun) | algebra | FC `OEIS/217785.lean` | Low-Med: s_n is the derivative of a cyclotomic-type polynomial; one direction may follow from Galois-group arguments | queued |  | the "if" direction alone is partial |
| 15 | MathOverflow 339137: factors of a 0-1 polynomial with nonneg coefficients are 0-1 | MathOverflow | algebra | FC `Mathoverflow/339137.lean` | Low-Med: low-degree cases are tractable; the general case resisted MO | queued |  | degree ≤ 4 case would be partial |
| 16 | Tan-arctan sum not an integer for n ≥ 5 (Amdeberhan–Medina–Moll) | arXiv 2607.05739 | number theory | FC `Arxiv/2607.05739/TanArctanSum.lean` | Low-Med: Gaussian-integer argument on ∏(1+ki); prime-splitting may settle it | queued |  |  |
| 17 | ArithmeticSumS conj. 4.1: S(k) > k for primes k > 5 | arXiv 2501.03234 | number theory | FC `Arxiv/2501.03234/ArithmeticSumS.lean` | Low-Med: needs explicit analytic bounds; Lean formalization heavy | queued |  |  |
| 18 | Equational theories 677 ⇒ 255 in finite magmas | ETP Problem 8.1 | algebra | FC `Other/EquationalTheories_677_255.lean` | Low-Med: a finite countermodel would be a `decide` proof, but the ETP team searched hard | queued |  |  |
| 19 | Erdős 203: m coprime to 6 with no prime 2^k3^l m + 1 | erdosproblems.com | number theory | FC `ErdosProblems/203.lean` | Low-Med: covering-congruence construction like Sierpiński numbers; verification in Lean is finite once found | queued |  |  |
| 20 | Kourovka 20.51: odd-order non-abelian group with exactly t classes, every odd t > 3 | Kourovka notebook | group theory | FC `Kourovka/20_51.lean` | Low-Med: explicit families (Frobenius groups) may cover residue classes of t | queued |  |  |
| 21 | Dean's conjecture, k = 5 | arXiv 2605.02731 | graph theory | FC `Arxiv/2605.02731/DeanCycles.lean` (variants.five) | Low: the only open case after a recent paper; hard | queued |  |  |
| 22 | Irving–Leather: their construction is optimal at powers of two | Thurber (Paper) | combinatorics | FC `Paper/IrvingLeatherStableMatchings.lean` | Low: n = 8 is a finite but huge check | queued |  |  |
| 23 | Kurepa's conjecture (!n ≢ 0 mod n) | Guy B44 | number theory | FC `Paper/Kurepa.lean` | Low: checked to huge bounds, no proof idea known | queued |  |  |
| 24 | Curling number conjecture (Chaffin–Sloane) | arXiv 0912.2382 | combinatorics on words | FC `Arxiv/0912.2382/CurlingNumberConjecture.lean` | Low: well studied | queued |  |  |
| 25 | Subprime Fibonacci: every sequence enters a cycle | arXiv 1207.5099 | number theory | FC `Arxiv/1207.5099/SubprimeFibonacci.lean` | Low: Collatz-like | queued |  |  |
| 26 | Erdős 1082 (i): n points, no three collinear, ≥ ⌊n/2⌋ distances | erdosproblems.com | discrete geometry | FC `ErdosProblems/1082.lean` | Low: famous distance problem | queued |  |  |
| 27 | Burning number conjecture | Bonato–Janssen–Roshanbin | graph theory | FC `Paper/BurningNumberConjecture.lean` | Low: known asymptotically, exact bound open | queued |  | special graph classes would be partial |
| 28 | Latin square of order 11 has a transversal | Wanless survey | combinatorics | FC `Paper/LatinSquare.lean` | Low: Ryser case; exhaustive search out of reach | queued |  |  |
| 29 | Multiplicative persistence ≤ 11 | arXiv 2110.04263 | number theory | FC `Arxiv/2110.04263/MultiplicativePersistence.lean` | Low: no known approach | queued |  |  |
| 30 | WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G) | Graffiti WOWII | graph theory | FC `WrittenOnTheWallII/GraphConjecture84.lean` | Med: induced-tree bounds via a BFS path often work; the δ=1 and δ=2 cases may be easy | needs review | gemini, gpt | Lean-verified by gemini; waiting for an independent statement review (LeanConjectures/WowiiConj84.lean) |
<!-- TABLE END -->
