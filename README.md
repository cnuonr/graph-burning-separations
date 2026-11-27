# Graph burning, the Slater number and power domination

Two infinite families of finite simple graphs disprove two inequalities in the data release accompanying Ján Pastorek's *AutoGraphForge*. The first family is bipartite. The second consists entirely of trees. Both have exact invariant values, verified in Lean 4. [Paper](https://arxiv.org/abs/2609.03478) · [Lean theorems](GraphBurning/Results.lean)

| Candidate inequality | Family proved in Lean | A concrete violation |
| --- | --- | --- |
| $b(G)\leq s(G)+1$ | For every $k\geq2$, a connected bipartite graph on $2k^2$ vertices has Slater number $s=2$ and burning number $b=k$. | $k=4$ gives 32 vertices and $4>2+1$. [Source row 16](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/audit_top_normalised.json#L274) |
| $\gamma_P(G)\leq 3b(G)-5$ | For every $m\geq2$, a tree on $3m+1$ vertices has burning number $b=3$ and power domination number $\gamma_P=m$. | $m=5$ gives 16 vertices and $5>3\cdot3-5$. [Source row 54](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/audit_top_normalised.json#L986) |

The row numbers are the `rank_all` values in the pinned, normalized audit table. The constructions show that burning time can grow arbitrarily at Slater number two, and that power domination can grow arbitrarily at burning number three.

## A path with one enlarged level

Begin with a path whose levels are $0,1,\ldots,k^2-1$. Add $k^2$ extra vertices at level 1. All vertices on consecutive levels are adjacent, and these are all the edges. Parity of the level gives a bipartition. The vertices on levels 0 and 2 each have at least $k^2$ neighbours. Together they meet the Slater degree-sum threshold. Every vertex misses a vertex at least two levels away, so one vertex cannot meet the threshold. Hence $s=2$.

A step along an edge changes the level by one. A fire of final radius $i$ can therefore reach at most $2i+1$ distinct levels. In $r$ rounds all fires together reach at most $1+3+\cdots+(2r-1)=r^2$ levels. Covering this graph requires $r\geq k$.

For the matching upper bound, give the fire of radius $i$ its source at level $i(i+1)$, for $0\leq i<k$, and ignite larger-radius sources first. It covers every vertex on levels $i^2$ through $(i+1)^2-1$. These intervals partition the entire path. The centers are on singleton levels, and their separations in the graph are large enough for every ignition to be legal. [Layered-path proof](GraphBurning/LayeredPath.lean) · [Graph burning and the path bound](https://arxiv.org/abs/1507.06524)

## A tree with pairs of sibling leaves

Join a root to $m$ stems, and give every stem two leaves. A fire at the root in round one reaches the whole tree by round three. With two rounds the first fire reaches only its closed neighbourhood, which misses both leaves of some branch when $m\geq2$. The second fire can cover only one of those leaves.

In power domination the initial seeds observe their closed neighbourhoods. An observed vertex can then force its sole unobserved neighbour. If a stem and its two leaves have no seed, both leaves start unobserved. Only their common stem could force either one, and the other leaf would still be unobserved. Induction keeps both unobserved forever. The branches are disjoint, so at least $m$ seeds are needed. Seeding the $m$ stems observes the entire tree immediately. [Tree and propagation proofs](GraphBurning/CherryTree.lean) · [Power domination](https://doi.org/10.1137/S0895480100375831)

## Verification

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins Mathlib. From the repository root, with Elan installed, run the following commands. The cache command downloads precompiled Mathlib dependencies for these proofs.

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Bipartite Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Order.Lattice.Nat Mathlib.Order.Interval.Finset.Nat Mathlib.Tactic.Ring Mathlib.Tactic.DeriveFintype Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Sum Mathlib.Data.Nat.Sqrt Mathlib.Data.List.Sort
lake build
lake env lean Audit.lean
python tools/replay.py
```

The [model](GraphBurning/Model.lean) uses Mathlib's simple graphs and walks. Burning schedules check both coverage and separation of ignition sources. Power domination is defined by iterating the observation rule. A [compatibility theorem](GraphBurning/SlaterOrder.lean) proves that the Slater witness condition agrees with summing the $k$ largest degrees in any descending vertex order, for every $k$ up to the order of the graph.

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of the four main theorems and the Slater compatibility theorem against `propext`, `Classical.choice`, and `Quot.sound`. The [replay script](tools/replay.py) uses Lean's bundled kernel checker to replay the compiled declarations of all five theorem-bearing modules against their imports.

The two concrete examples can also be checked with Python's standard library. The script computes shortest paths, searches legal ignition schedules, sorts degrees, and enumerates seed sets with the power-domination rule.

```sh
python tools/check_examples.py
```

## Attribution

Research initiated by **cnuonr**. OpenAI Codex developed the counterfamilies, proofs, Lean formalization, and finite checks for this investigation. The candidate inequalities come from Ján Pastorek's released data. [AutoGraphForge](https://github.com/JanPastorek/AutoGraphForge)
