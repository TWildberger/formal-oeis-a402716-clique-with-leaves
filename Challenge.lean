/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Palomar v0.4 Challenge Specification (`module` header, stock Mathlib v4.36.0
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 0 sibling imports):

Unconditional formal resolution of the open extremal graph-polynomial conjecture
`OeisA402716.clique_with_leaves` (`FormalConjectures/OEIS/402716.lean`,
`@[category research open, AMS 5]`):
  For every `n ≥ 1`, the minimum number `a(n)` of nonzero terms in the multilinearly
  reduced edge polynomial `1 - ∏_{uv ∈ E(G)} (1 - x_u x_v) mod (x_i^2 - x_i)` over all
  connected simple graphs `G` on `n` vertices equals the minimum of
    `2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i : Fin k, (2 ^ l i - 1)`
  over all `1 ≤ k ≤ n` and all weak compositions `∑ i, l i = n - k`
  (achieved by a clique `K_k` with `l_i` pendant leaves attached to vertex `i`).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Basic

@[expose] public section

namespace OeisA402716

/-- Order vertices so each vertex after the first has an earlier neighbour.
Such an order exists by growing a connected set one vertex at a time. Conversely
every such order gives a connected graph. Store pairs of the vertex bit and
the mask of its earlier neighbours, in reverse order
(verbatim from `FormalConjectures/OEIS/402716.lean`). -/
def graphs : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (graphs n).flatMap fun g ↦
    ((List.range (2 ^ n)).filter fun m ↦ n == 0 || m != 0).map fun m ↦ (2 ^ n, m) :: g

/-- Alternating sum over independent subsets of the mask `S`. Split according
to whether the last vertex belongs to the subset. Including it deletes all
its neighbours among the remaining vertices and reverses the sign
(verbatim from `FormalConjectures/OEIS/402716.lean`). -/
def alternating : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 1
  | (b, m) :: g, s =>
    if s &&& b = 0 then alternating g s
    else alternating g s - alternating g (s - (s &&& m))

/-- On a Boolean input the edge polynomial is one minus the indicator of
independence. By inclusion-exclusion, the coefficient for a nonempty support
`S` is `(-1)^{|S|+1}` times the alternating sum. Its constant term is zero
(verbatim from `FormalConjectures/OEIS/402716.lean`). -/
def terms (n : ℕ) (g : List (ℕ × ℕ)) : ℕ :=
  ((List.range (2 ^ n)).filter fun s ↦ s != 0 && alternating g s != 0).length

/-- Minimise over connected graphs up to relabelling
(verbatim from `FormalConjectures/OEIS/402716.lean`). -/
def a (n : ℕ) : ℕ :=
  (graphs n).foldl (fun best g ↦ min best (terms n g)) (2 ^ n)

/-- **T01 (Small-Order Exact Values `a(1)..a(5)`):**
Exact evaluations matching the upstream test suite `a(1) = 0, a(2) = 1, a(3) = 3,
a(4) = 5, a(5) = 9`. -/
theorem a_small_values :
    a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 5 ∧ a 5 = 9 := by
  sorry

open scoped Classical in
/-- **T02 (Maximal-Independent-Set Multilinear Projection Bound):**
For every finite simple graph `G` on `V` and every maximal independent set `A : Finset V`,
at least `2 ^ (|V| - |A|)` subsets `S ⊆ V` have nonzero independence-polynomial evaluation
`I(G[S]; -1) ≠ 0`. -/
theorem mis_projection_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hind : G.IsIndepSet (A : Set V))
    (hmax : ∀ v : V, v ∉ A → ∃ u ∈ A, G.Adj u v) :
    2 ^ (Finset.univ \ A).card ≤
      (Finset.univ.filter (fun S : Finset V =>
        (∑ I ∈ S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          (-1 : ℤ) ^ I.card) ≠ 0)).card := by
  sorry

/-- **T03 (Bollobás–Cockayne Minimum Dominating Set External Private Neighbor Theorem):**
Every connected finite simple graph `G` on at least two vertices admits a dominating set
`D` of minimum cardinality such that every `x ∈ D` has an external private neighbor
`y ∉ D` (`G.Adj x y` and `∀ x' ∈ D, x' ≠ x → ¬ G.Adj x' y`). -/
theorem bollobas_cockayne_private_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ D : Finset V,
      (∀ v : V, v ∈ D ∨ ∃ x ∈ D, G.Adj x v) ∧
      (∀ D' : Finset V, (∀ v : V, v ∈ D' ∨ ∃ x ∈ D', G.Adj x v) → D.card ≤ D'.card) ∧
      (∀ x ∈ D, ∃ y : V, y ∉ D ∧ G.Adj x y ∧ ∀ x' ∈ D, x' ≠ x → ¬ G.Adj x' y) := by
  sorry

open scoped Classical in
/-- **T04 (Connected Star-Partition Signed-Projection Bound):**
If a connected finite simple graph `G` is partitioned into `k ≥ 2` pairwise disjoint star
blocks `B : Fin k → Finset V` with centers `x : Fin k → V` (`x i ∈ B i`, every
`v ∈ B i \ {x i}` adjacent to `x i`, and `1 ≤ (B i).card - 1`), then the number of
subsets `S ⊆ V` with `I(G[S]; -1) ≠ 0` is at least
`2 ^ k * (2 + ∑ i : Fin k, (2 ^ ((B i).card - 2) - 1)) - 2`. -/
theorem star_partition_connectivity_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (k : ℕ) (hk : 2 ≤ k) (B : Fin k → Finset V) (x : Fin k → V)
    (hpart_cov : ∀ v : V, ∃ i : Fin k, v ∈ B i)
    (hpart_disj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j))
    (hx_mem : ∀ i : Fin k, x i ∈ B i)
    (hx_star : ∀ i : Fin k, ∀ v ∈ B i, v ≠ x i → G.Adj (x i) v)
    (hl_pos : ∀ i : Fin k, 2 ≤ (B i).card) :
    2 ^ k * (2 + ∑ i : Fin k, (2 ^ ((B i).card - 2) - 1)) - 2 ≤
      (Finset.univ.filter (fun S : Finset V =>
        (∑ I ∈ S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          (-1 : ℤ) ^ I.card) ≠ 0)).card := by
  sorry

/-- **T05 (Verbatim Resolution of Open Conjecture `OeisA402716.clique_with_leaves`):**
`a(n)` is the minimum of `2^k - k - 1 + 2^{k-1} ∑_{i=1}^k (2^{l_i} - 1)` over all
`1 ≤ k ≤ n` and all weak compositions `l_1 + ... + l_k = n - k`
(verbatim from `FormalConjectures/OEIS/402716.lean`). -/
theorem clique_with_leaves (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  sorry

end OeisA402716
