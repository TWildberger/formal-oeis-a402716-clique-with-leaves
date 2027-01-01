# Unconditional Resolution of Open Conjecture OeisA402716.clique_with_leaves via Bollobas-Cockayne Star Partitions and Signed Multilinear Projections

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Stock-`Mathlib` **Lean `v4.36.0`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization **unconditionally resolving** the open extremal graph-polynomial conjecture **`OeisA402716.clique_with_leaves`** from `google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/402716.lean`, `@[category research open, AMS 5]`):

$$a(n) = \min_{1 \le k \le n,\; \sum_{i=1}^k \ell_i = n - k} \left(2^k - k - 1 + 2^{k-1} \sum_{i=1}^k (2^{\ell_i} - 1)\right) \qquad (\forall n \ge 1),$$

where $a(n)$ ([OEIS A402716](https://oeis.org/A402716)) is the minimum number of nonzero terms in $1 - \prod_{uv \in E(G)} (1 - x_u x_v) \bmod (x_i^2 - x_i)$ over all connected simple graphs $G$ on $n$ vertices.

The upstream bitmask-list definitions (`graphs`, `alternating`, `terms`, `a`) and target theorem signature `OeisA402716.clique_with_leaves` are copied verbatim from `FormalConjectures/OEIS/402716.lean`. Palomar `v0.4` compliant (`module` headers, `0 sorry` outside `Challenge.lean` stubs, `0 native_decide`, `0 Lean.ofReduceBool`, `0 Lean.ofReduceNat`, standard axioms `[propext, Classical.choice, Quot.sound]` only; clean-room proof developed under Tyler Wildberger's direction, prior published proof unknown).

## Proof Overview & Co-Minimizer Obstruction Discovery

A natural attempt is to take a minimum dominating set $D = \{x_1, \dots, x_k\}$ ($k = \gamma(G)$) with external private neighbors (Bollobás–Cockayne, 1979), partition $V(G)$ into $k$ stars of non-center sizes $\ell_1, \dots, \ell_k \ge 1$, and compare $\operatorname{terms}(G)$ directly against $F(k; \ell_1, \dots, \ell_k)$. Exhaustive enumeration reveals that **this direct domination-number comparison fails starting at $n = 6$**: on the $6$-vertex tree $T_6$ formed by attaching one leaf and two pendant $P_2$-legs to a central hub, $\gamma(T_6) = 3$ with $F(3; 1, 1, 1) = 16$, yet $\operatorname{terms}(T_6) = 13 = F(2; 2, 2) = a(6)$ (and more generally a hub with $a$ leaves and $b$ pendant $P_2$-legs has $2^{a+b} + 2^{b+1} - 3$ nonzero terms, tying $a(n)$ at $n = 5, 6, 7, 8$).

Our proof overcomes this obstruction without polynomial-ring machinery via a pure `Finset` Fubini cancellation identity on $c(S) = (-1)^{|S|} I(G[S]; -1)$:

1. **`a_small_values` (`T01`)**: Exact kernel evaluations `a 1 = 0, a 2 = 1, a 3 = 3, a 4 = 5, a 5 = 9`.
2. **`mis_projection_lower_bound` (`T02`)**: For any maximal independent set $A$ of $G[U]$ and $R \subseteq U \setminus A$, $\sum_{T \subseteq A} c(R \cup T) = (-1)^{|R|} \neq 0$, yielding at least $2^{|V \setminus A|}$ nonzero supports.
3. **`bollobas_cockayne_private_neighbor` (`T03`)**: Maximizing internal edges $|E(G[D])|$ among minimum-cardinality dominating sets guarantees an external private neighbor $y_i \notin D$ for every $x_i \in D$.
4. **`star_partition_connectivity_bound` (`T04`)**: Redefining designated block mates locally to capture cross-edges yields $\ge 3 + 2 \sum_{i \in J} (2^{\ell_i - 1} - 1)$ full supports on every cross-edge block subset $J$; combined with the connected quotient bound $i(Q) \le 2^{k-1} + 1$ (proved via farthest-vertex deletion), this gives $1 + \operatorname{terms}(G) \ge 2^k \bigl(2 + \sum_{i=1}^k (2^{\ell_i - 1} - 1)\bigr) - 2$ (tight on $T_6$).
5. **`clique_with_leaves` (`T05`)**: When every $\ell_i \ge 2$, missing center-edges $x_p x_q \notin E(G)$ unlock two-block extra-satellite projections ($+2^k$ per missing edge, dominating the $\le 3 \cdot 2^{k-2}$ lost core/single-private-leaf supports independently of edges inside $Y$); when some $\ell_{i_0} = 1$, secant-line discrete convexity of $x \mapsto 2^x$ shows `T04` dominates $1 + F(k'; \ell')$ for $k' = k - 1$ ($n \ge 3k - 1$) or $k' = \lfloor (k + 1)/2 \rfloor$ ($2k \le n \le 3k - 2$); and explicit bitmask encoding into `graphs n` establishes upper-bound achievability.

## Build & Fresh Kernel Verification

```bash
lake build Challenge Solution Audit
lake env lean Audit.lean
lake env leanchecker --fresh Audit
```
