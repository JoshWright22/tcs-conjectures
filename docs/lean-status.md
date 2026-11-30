# Lean status

For each result: the Lean file, what kind of claim it makes, and how its statement was checked. `full`/`negation` claims are kernel-matched against google-deepmind/formal-conjectures (pinned `d0fda09`); `ours`/`partial` claims carry definition sanity tests and two independent statement reviews.

| Problem | Lean file | Status | Statement check |
| :--- | :--- | :--- | :--- |
| [Plurality problem with three colours: exact number of comparisons for small n (between 3⌊n/2⌋ − 2 and ⌊5n/3⌋ − 2)](../results/plurality-problem-with-three-colours/) | [`PluralityProblemWithThreeColours.lean`](../results/plurality-problem-with-three-colours/PluralityProblemWithThreeColours.lean) | partial | our statement, reviewed |
| [Recursive teaching dimension: a class with RTD/VCD > 5/3, or VCD = 2 with RTD = 4](../results/recursive-teaching-dimension/) | [`RecursiveTeachingDimension.lean`](../results/recursive-teaching-dimension/RecursiveTeachingDimension.lean) | prior work found | our statement, reviewed |
| [WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G)](../results/wowii-conj-84/) | [`WowiiConj84.lean`](../results/wowii-conj-84/WowiiConj84.lean) | prior work found | formal-conjectures kernel match |
