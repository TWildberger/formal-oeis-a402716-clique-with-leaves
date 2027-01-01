/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Palomar v0.4 Solution (`module` header, stock Mathlib v4.36.0
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 0 sorry, 0 native_decide,
0 Lean.ofReduceBool, 0 Lean.ofReduceNat):

Complete proofs of all 5 theorems in `namespace OeisA402716`, culminating in the
unconditional resolution of `@[category research open, AMS 5]` `OeisA402716.clique_with_leaves`
(`FormalConjectures/OEIS/402716.lean`).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Basic
import FormalOeisA402716.BitmaskBridge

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

private lemma graphs_eq_graphsCode : ∀ n : ℕ, graphs n = FormalOeisA402716.graphsCode n
  | 0 => rfl
  | n + 1 => by simp [graphs, FormalOeisA402716.graphsCode, graphs_eq_graphsCode n]

private lemma alternating_eq_altCode :
    ∀ (g : List (ℕ × ℕ)) (s : ℕ), alternating g s = FormalOeisA402716.altCode g s
  | [], _ => rfl
  | (b, m) :: g, s => by
    simp [alternating, FormalOeisA402716.altCode,
      alternating_eq_altCode g s, alternating_eq_altCode g (s - (s &&& m))]

private lemma terms_eq_termsCode (n : ℕ) (g : List (ℕ × ℕ)) :
    terms n g = FormalOeisA402716.termsCode n g := by
  simp [terms, FormalOeisA402716.termsCode, alternating_eq_altCode]

private lemma a_eq_aCode (n : ℕ) : a n = FormalOeisA402716.aCode n := by
  unfold a FormalOeisA402716.aCode
  rw [graphs_eq_graphsCode]
  congr 1
  funext best g
  rw [terms_eq_termsCode]

private lemma aCode_small_values :
    FormalOeisA402716.aCode 1 = 0 ∧
    FormalOeisA402716.aCode 2 = 1 ∧
    FormalOeisA402716.aCode 3 = 3 ∧
    FormalOeisA402716.aCode 4 = 5 ∧
    FormalOeisA402716.aCode 5 = 9 := by
  have hsum1 : ∀ g : Fin 1 → ℕ, (∑ i : Fin 1, g i) = g 0 := by
    intro g
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [hu, Finset.sum_singleton]
  have hsum2 : ∀ g : Fin 2 → ℕ, (∑ i : Fin 2, g i) = g 0 + g 1 := by
    intro g
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have hpow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m; induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hsum_le : ∀ (k : ℕ) (l : Fin k → ℕ), (∑ i : Fin k, l i) ≤ ∑ i : Fin k, (2 ^ l i - 1) := by
    intro k l
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := hpow (l i)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := FormalOeisA402716.clique_with_leaves_aCode 1 (by decide)
    have hub : FormalOeisA402716.aCode 1 ≤ 0 :=
      h.2 ⟨1, le_rfl, le_rfl, fun _ => 0, by rw [hsum1], by rw [hsum1]; decide⟩
    omega
  · have h := FormalOeisA402716.clique_with_leaves_aCode 2 (by decide)
    have hub : FormalOeisA402716.aCode 2 ≤ 1 :=
      h.2 ⟨1, le_rfl, by decide, fun _ => 1, by rw [hsum1], by rw [hsum1]; decide⟩
    obtain ⟨k, hk1, hk2, l, hsum, hEq⟩ := h.1
    suffices hlb : 1 ≤ FormalOeisA402716.aCode 2 by omega
    rw [hEq]
    have hkc : k = 1 ∨ k = 2 := by omega
    rcases hkc with rfl | rfl
    · rw [hsum1] at hsum ⊢; rw [hsum]; decide
    · change 1 ≤ 4 - 2 - 1 + 2 * ∑ i, (2 ^ l i - 1); omega
  · have h := FormalOeisA402716.clique_with_leaves_aCode 3 (by decide)
    have hub : FormalOeisA402716.aCode 3 ≤ 3 :=
      h.2 ⟨1, le_rfl, by decide, fun _ => 2, by rw [hsum1], by rw [hsum1]; decide⟩
    obtain ⟨k, hk1, hk3, l, hsum, hEq⟩ := h.1
    suffices hlb : 3 ≤ FormalOeisA402716.aCode 3 by omega
    rw [hEq]
    have hkc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkc with rfl | rfl | rfl
    · rw [hsum1] at hsum ⊢; rw [hsum]; decide
    · have hle := hsum_le 2 l; rw [hsum] at hle
      change 3 ≤ 4 - 2 - 1 + 2 * ∑ i, (2 ^ l i - 1); omega
    · change 3 ≤ 8 - 3 - 1 + 4 * ∑ i, (2 ^ l i - 1); omega
  · have h := FormalOeisA402716.clique_with_leaves_aCode 4 (by decide)
    have hub : FormalOeisA402716.aCode 4 ≤ 5 :=
      h.2 ⟨2, by decide, by decide, fun _ => 1, by rw [hsum2], by rw [hsum2]; decide⟩
    obtain ⟨k, hk1, hk4, l, hsum, hEq⟩ := h.1
    suffices hlb : 5 ≤ FormalOeisA402716.aCode 4 by omega
    rw [hEq]
    have hkc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hkc with rfl | rfl | rfl | rfl
    · rw [hsum1] at hsum ⊢; rw [hsum]; decide
    · rw [hsum2] at hsum ⊢
      have hl0 : l 0 = 0 ∨ l 0 = 1 ∨ l 0 = 2 := by omega
      rcases hl0 with h0 | h1 | h2
      · have hl1 : l 1 = 2 := by omega
        rw [h0, hl1]; decide
      · have hl1 : l 1 = 1 := by omega
        rw [h1, hl1]; decide
      · have hl1 : l 1 = 0 := by omega
        rw [h2, hl1]; decide
    · have hle := hsum_le 3 l; rw [hsum] at hle
      change 5 ≤ 8 - 3 - 1 + 4 * ∑ i, (2 ^ l i - 1); omega
    · change 5 ≤ 16 - 4 - 1 + 8 * ∑ i, (2 ^ l i - 1); omega
  · have h := FormalOeisA402716.clique_with_leaves_aCode 5 (by decide)
    have hub : FormalOeisA402716.aCode 5 ≤ 9 :=
      h.2 ⟨2, by decide, by decide, fun i => if i = 0 then 2 else 1,
        by rw [hsum2]; decide, by rw [hsum2]; decide⟩
    obtain ⟨k, hk1, hk5, l, hsum, hEq⟩ := h.1
    suffices hlb : 9 ≤ FormalOeisA402716.aCode 5 by omega
    rw [hEq]
    have hkc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl
    · rw [hsum1] at hsum ⊢; rw [hsum]; decide
    · rw [hsum2] at hsum ⊢
      have hl0 : l 0 = 0 ∨ l 0 = 1 ∨ l 0 = 2 ∨ l 0 = 3 := by omega
      rcases hl0 with h0 | h1 | h2 | h3
      · have hl1 : l 1 = 3 := by omega
        rw [h0, hl1]; decide
      · have hl1 : l 1 = 2 := by omega
        rw [h1, hl1]; decide
      · have hl1 : l 1 = 1 := by omega
        rw [h2, hl1]; decide
      · have hl1 : l 1 = 0 := by omega
        rw [h3, hl1]; decide
    · have hle := hsum_le 3 l; rw [hsum] at hle
      change 9 ≤ 8 - 3 - 1 + 4 * ∑ i, (2 ^ l i - 1); omega
    · change 9 ≤ 16 - 4 - 1 + 8 * ∑ i, (2 ^ l i - 1); omega
    · change 9 ≤ 32 - 5 - 1 + 16 * ∑ i, (2 ^ l i - 1); omega

/-- **T01 (Small-Order Exact Values `a(1)..a(5)`):**
Exact evaluations matching the upstream test suite `a(1) = 0, a(2) = 1, a(3) = 3,
a(4) = 5, a(5) = 9`. -/
theorem a_small_values :
    a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 5 ∧ a 5 = 9 := by
  simp only [a_eq_aCode]
  exact aCode_small_values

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
          (-1 : ℤ) ^ I.card) ≠ 0)).card :=
  FormalOeisA402716.mis_projection_card_le G A hind hmax

/-- **T03 (Bollobás–Cockayne Minimum Dominating Set External Private Neighbor Theorem):**
Every connected finite simple graph `G` on at least two vertices admits a dominating set
`D` of minimum cardinality such that every `x ∈ D` has an external private neighbor
`y ∉ D` (`G.Adj x y` and `∀ x' ∈ D, x' ≠ x → ¬ G.Adj x' y`). -/
theorem bollobas_cockayne_private_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ D : Finset V,
      (∀ v : V, v ∈ D ∨ ∃ x ∈ D, G.Adj x v) ∧
      (∀ D' : Finset V, (∀ v : V, v ∈ D' ∨ ∃ x ∈ D', G.Adj x v) → D.card ≤ D'.card) ∧
      (∀ x ∈ D, ∃ y : V, y ∉ D ∧ G.Adj x y ∧ ∀ x' ∈ D, x' ≠ x → ¬ G.Adj x' y) :=
  FormalOeisA402716.bollobas_cockayne_exists G hconn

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
          (-1 : ℤ) ^ I.card) ≠ 0)).card :=
  FormalOeisA402716.star_partition_card_le G hconn k hk B x
    hpart_cov hpart_disj hx_mem hx_star hl_pos

/-- **T05 (Verbatim Resolution of Open Conjecture `OeisA402716.clique_with_leaves`):**
`a(n)` is the minimum of `2^k - k - 1 + 2^{k-1} ∑_{i=1}^k (2^{l_i} - 1)` over all
`1 ≤ k ≤ n` and all weak compositions `l_1 + ... + l_k = n - k`
(verbatim from `FormalConjectures/OEIS/402716.lean`). -/
theorem clique_with_leaves (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  rw [a_eq_aCode n]
  exact FormalOeisA402716.clique_with_leaves_aCode n hn

end OeisA402716
