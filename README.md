# Erdős Problem 21 (Erdős–Lovász Lower Bound) and Erdős Problem 573 (`{C_4, C_5}`-Free Upper Bound), in Lean 4

This repository contains machine-checked Lean 4 proofs of two solved extremal combinatorics theorems stated in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

1. **[Erdős Problem 21](https://www.erdosproblems.com/21) (`Erdos21.erdos_21.variants.lower`)** — Erdős and Lovász (1975) proved that if $f(n)$ is the minimal size of an intersecting family $\mathcal{F}$ of $n$-element sets such that every set $S$ with $|S| \le n - 1$ is disjoint from at least one member $A \in \mathcal{F}$, then for all $n \ge 0$,
   $$\frac{8}{3}n - 3 \le f(n).$$
2. **[Erdős Problem 573](https://www.erdosproblems.com/573) (`Erdos573.erdos_573.variants.c4_c5`)** — Erdős and Simonovits (1982) proved that $\mathrm{ex}(n; \{C_4, C_5\}) = (n/2)^{3/2} + O(n)$. Following `FormalConjectures/ErdosProblems/573.lean` verbatim, this repository proves the upper-bound half:
   $$\exists C \in \mathbb{R},\; \forall^\infty n \in \mathbb{N},\quad \mathrm{ex}(n; \{C_4, C_5\}) \le \left(\frac{n}{2}\right)^{3/2} + C n,$$
   established unconditionally for every $n \ge 0$ with the explicit linear constant $C = 2$ (`Erdos573.erdos_573_c4_c5_real_all_n`).

Both statements and their supporting definitions (`Erdos21.IsErdosLovaszFamily`, `Erdos21.f`, and `Erdos573.cycleExtremalNumber`) match [`FormalConjectures/ErdosProblems/21.lean`](https://github.com/google-deepmind/formal-conjectures/blob/35e92bf1e2652d59a6f1a104cff7b81d001a6bc8/FormalConjectures/ErdosProblems/21.lean) and [`FormalConjectures/ErdosProblems/573.lean`](https://github.com/google-deepmind/formal-conjectures/blob/35e92bf1e2652d59a6f1a104cff7b81d001a6bc8/FormalConjectures/ErdosProblems/573.lean) character-for-character.

## Edge cases and definition alignment

- **`Erdos21.IsErdosLovaszFamily` and `Erdos21.f`**: At $n = 0$, no family satisfies `IsErdosLovaszFamily 0 F` (taking $S = \emptyset$ gives $|S| = 0 \le 0 - 1$, requiring a member of $\mathcal{F}$ of cardinality $0$ while pairwise intersections must be nonempty), so `Nat.sInf` evaluates on the empty set to `f 0 = 0`, where $(8/3)\cdot 0 - 3 = -3 \le 0$ holds trivially. For every $n \ge 1$, the set of admissible family sizes is nonempty, witnessed by all $n$-subsets of $\{0, \dots, 2n - 2\}$ (`exists_erdosLovaszFamily`), and quantifying over `Finset (Finset ℕ)` is equivalent to finite hypergraphs because disjointness against sets of size $\le n - 1$ reduces to subsets of `F.biUnion id`.
- **`Erdos573.cycleExtremalNumber`**: Defined as the `Finset.sup` of `G.edgeFinset.card` over all `G : SimpleGraph (Fin n)` with `∀ k ∈ L, (cycleGraph k).Free G` (forbidding non-induced copies via `SimpleGraph.Copy`). For $L = \{4, 5\}$ and every $n \ge 0$, the empty graph on `Fin n` belongs to the filtered `Finset`, so `cycleExtremalNumber {4, 5} n` equals the exact maximum edge count among $\{C_4, C_5\}$-free simple graphs on $n$ vertices (with value $0$ at $n = 0$).

## Proof overview

### 1. `Erdos21And573/Erdos21Lower.lean` (`(8/3)n - 3 ≤ f(n)`)

For $n \ge 2$ and any Erdős–Lovász family $\mathcal{F}$ of order $n$:
- **Degree-$\ge 4$ peeling (`peel_deg_four`)**: Greedily removes vertices of degree at least $4$, collecting a set $S$ and a residual $n$-uniform intersecting subfamily $\mathcal{J}$ of maximum degree at most $3$ with $4|S| + |\mathcal{J}| \le |\mathcal{F}|$ such that any transversal $T$ of $\mathcal{J}$ extends to a transversal $S \cup T$ of $\mathcal{F}$.
- **Maximum-degree-$\le 3$ transversal bound (`cover_of_deg_le_three`)**: Strong induction on $|\mathcal{J}|$ extracts degree-$3$ vertices (reducing $|\mathcal{J}|$ by $3$ per vertex) until maximum degree drops to $\le 2$, where `card_le_of_max_deg_le` gives $|\mathcal{J}| \le n + 1$ and pairwise-intersection greedy covering (`exists_cover_two_step`) yields $2|T| \le |\mathcal{J}| + 1$, giving $6|T| \le 2|\mathcal{J}| + n + 4$.
- Combining $|S| + |T| \ge |S \cup T| \ge n$ with $|\mathcal{J}| \le 2n + 1$ yields $8n \le 3|\mathcal{F}| + 9$, hence $(8/3)n - 3 \le f(n)$.

### 2. `Erdos21And573/Erdos573C4C5.lean` (`ex(n; {C_4, C_5}) ≤ (n/2)^{3/2} + 2n`)

For any $\{C_4, C_5\}$-free graph $G$ on `Fin n` with $e = |E(G)|$:
- **$C_4$-free cherry bound (`kst_degree_sq_sum_bound`)**: Pairwise common neighborhoods satisfy $|N(x) \cap N(y)| \le 1$ for $x \ne y$, giving $\sum_v d(v)^2 \le n(n - 1) + 2e$.
- **Elementary Blakley–Roy inequality (`blakley_roy_degree_prod_bound_nat`)**: Proves the rational inequality $3 \le d_u d_v / t^2 + t / d_u + t / d_v$ for $t = 2e/n > 0$ (`rat_edge_weight_ineq`) and sums over directed edges to obtain $(2e)^3 \le n^2 \sum_{u} \sum_{v \in N(u)} d(u) d(v)$.
- **$\{C_4, C_5\}$-free second-neighborhood packing (`c4_c5_free_degree_prod_upper`)**: For each edge $xy$, the exterior neighborhoods $N^*(a) = N(a) \setminus (\{x, y\} \cup N(x) \cup N(y))$ across $a \in A_{xy} \cup A_{yx}$ are pairwise disjoint (`pairwise_disjoint_Nstar_same` from $C_4$-freeness, `disjoint_Nstar_cross` from $C_5$-freeness), bounding $\sum_{u} \sum_{v \in N(u)} d(v) d(u) \le e n + 3 \sum_x d(x)^2$.
- Combining the three bounds gives the cubic inequality $8e^3 \le n^2(e n + 3(n(n-1) + 2e))$ (`cycleExtremalNumber_c4_c5_cubic_bound`), from which polynomial factorization around $M + 2n$ with $M = (n/2)^{3/2}$ proves $e \le (n/2)^{3/2} + 2n$ for all $n \ge 0$.

## Related Lean 4 formalizations

- [`ChironTheCentaur/formal-conjectures-proofs`](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/4fa208311ee06bdf9b6c487caebed095cf257abd/FormalConjecturesProofs/Erdos21FC.lean) (Skyler Niedzielski) contains a parallel independent Lean 4 proof of `Erdos21.erdos_21.variants.lower` (`Erdos573.erdos_573.variants.c4_c5` is not formalized there). Zero code was copied.
- [`plby/lean-proofs`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos21.lean) formalizes Kahn's (1994) linear upper bound $f(n) \le C n$ (`Erdos21.erdos_21`), rather than the Erdős–Lovász $(8/3)n - 3$ lower bound.
- Not formalized in this repository: Kahn's upper bound `erdos_21`, the open $3n + O(1)$ conjecture `erdos_21.variants.three_n`, exact small values `erdos_21.variants.small_values`, the matching polarity-graph lower bound $\mathrm{ex}(n; \{C_4, C_5\}) \ge (n/2)^{3/2} - O(n)$, `erdos_573.variants.kst`, and `erdos_573`.

## Layout

- `Challenge.lean`: verbatim definitions and target theorem statements with `sorry` and narrow Mathlib submodule imports.
- `Solution.lean`: root solution module exporting the proved declarations.
- `Erdos21And573.lean`: umbrella module importing `Erdos21Lower` and `Erdos573C4C5`.
- `Erdos21And573/Erdos21Lower.lean`: complete proof of `Erdos21.erdos_21.variants.lower`.
- `Erdos21And573/Erdos573C4C5.lean`: complete proof of `Erdos573.erdos_573.variants.c4_c5`.
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) configuration and v0.4 metadata.

## Checking

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Built with Lean `v4.37.0-rc1` and Mathlib pinned in `lake-manifest.json`. Both theorems depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and disclosure

All Lean source code was written by AI coding agents and mechanically checked by Lean, NanoDa, and `con-ron` via `lake comparator`; no human edited the Lean source or reviewed the proofs line by line. Full provenance metadata is recorded in `formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- P. Erdős and L. Lovász, *Problems and results on $3$-chromatic hypergraphs and some related questions*, in *Infinite and Finite Sets* (Colloq. Math. Soc. János Bolyai, Vol. 10), North-Holland (1975), 609–627.
- P. Erdős and M. Simonovits, *Compactness results in extremal graph theory*, Combinatorica 2 (1982), 275–288.
- G. R. Blakley and P. Roy, *An inequality for symmetric nonnegative matrices*, Bull. Amer. Math. Soc. 71 (1965), 218–221.
- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. 3 (1954), 50–57.
