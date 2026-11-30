# Lean status

For each result: the Lean file, what kind of claim it makes, and how its statement was checked. `full`/`negation` claims are kernel-matched against google-deepmind/formal-conjectures (pinned `d0fda09`); `ours`/`partial` claims carry definition sanity tests and two independent statement reviews.

| Problem | Lean file | Status | Statement check |
| :--- | :--- | :--- | :--- |
| [WOWII Conj. 84: tree(G) ≥ 2·rad(G)/δ(G)](../results/wowii-conj-84/) | [`WowiiConj84.lean`](../results/wowii-conj-84/WowiiConj84.lean) | prior work found | formal-conjectures kernel match |
