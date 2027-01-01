/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Bollobás–Cockayne (1979) minimum dominating set private-neighbor theorem (`T03`),
star-block decomposition of any connected nontrivial finite simple graph,
Case 2 (`∀ i, 2 ≤ l i`) missing-center-edge compensation bound, and the unified
connected-graph lower bound `∃ (k', l'), 1 + cliqueLeavesVal k' l' ≤ |{S : altSum G S ≠ 0}|`.
-/
module

public import FormalOeisA402716.Arithmetic
public import FormalOeisA402716.Projection

@[expose] public section

namespace FormalOeisA402716

open scoped Classical

section BollobasCockayne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D` dominates every vertex of `G`. -/
def IsDomSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ ∃ x ∈ D, G.Adj x v

/-- Ordered internal edge count `2 * |E(G[D])|` used as the Bollobás–Cockayne tie-breaker. -/
def internalEdgeScore (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : ℕ :=
  ((D ×ˢ D).filter (fun p => G.Adj p.1 p.2)).card

/-- **Bollobás–Cockayne (1979) External Private Neighbor Theorem (`T03`):**
Every connected finite simple graph `G` on `[Nontrivial V]` admits a minimum-cardinality
dominating set `D` such that every `x ∈ D` has an external private neighbor `y ∉ D`. -/
theorem bollobas_cockayne_exists [Nontrivial V] (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ D : Finset V,
      IsDomSet G D ∧
      (∀ D' : Finset V, IsDomSet G D' → D.card ≤ D'.card) ∧
      (∀ x ∈ D, ∃ y : V, y ∉ D ∧ G.Adj x y ∧ ∀ x' ∈ D, x' ≠ x → ¬ G.Adj x' y) := by
  classical
  set DomAll := (Finset.univ : Finset (Finset V)).filter (fun D => IsDomSet G D)
  have hUnivDom : Finset.univ ∈ DomAll := by
    simp only [DomAll, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v; exact Or.inl (Finset.mem_univ v)
  obtain ⟨Dmin, hDmin_mem, hDmin_le⟩ :=
    Finset.exists_min_image DomAll Finset.card ⟨Finset.univ, hUnivDom⟩
  set k := Dmin.card
  set MinDom := DomAll.filter (fun D => D.card = k)
  have hMinDom_ne : MinDom.Nonempty := ⟨Dmin, Finset.mem_filter.2 ⟨hDmin_mem, rfl⟩⟩
  obtain ⟨D, hD_mem, hD_max⟩ :=
    Finset.exists_max_image MinDom (internalEdgeScore G) hMinDom_ne
  simp only [MinDom, DomAll, Finset.mem_filter, Finset.mem_univ, true_and] at hD_mem
  rcases hD_mem with ⟨hD_dom, hD_card⟩
  refine ⟨D, hD_dom, ?_, ?_⟩
  · intro D' hD'
    rw [hD_card]
    exact hDmin_le D' (Finset.mem_filter.2 ⟨Finset.mem_univ D', hD'⟩)
  · intro x hxD
    by_contra hno
    push_neg at hno
    -- Step 1: x is isolated inside G[D] (otherwise D.erase x would dominate V!)
    have hx_iso : ∀ x' ∈ D, x' ≠ x → ¬ G.Adj x' x := by
      intro x' hx'D hx'ne hadj_xx'
      have hdom_er : IsDomSet G (D.erase x) := by
        intro v
        by_cases hvD : v ∈ D
        · by_cases hvx : v = x
          · subst hvx
            exact Or.inr ⟨x', Finset.mem_erase.2 ⟨hx'ne, hx'D⟩, hadj_xx'⟩
          · exact Or.inl (Finset.mem_erase.2 ⟨hvx, hvD⟩)
        · rcases hD_dom v with hv_in | ⟨z, hzD, hadj_zv⟩
          · exact (hvD hv_in).elim
          · by_cases hzx : z = x
            · subst hzx
              obtain ⟨x'', hx''D, hx''ne, hadj_x''v⟩ := hno v hvD hadj_zv
              exact Or.inr ⟨x'', Finset.mem_erase.2 ⟨hx''ne, hx''D⟩, hadj_x''v⟩
            · exact Or.inr ⟨z, Finset.mem_erase.2 ⟨hzx, hzD⟩, hadj_zv⟩
      have hle := hDmin_le (D.erase x) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdom_er⟩)
      have hcard_er : (D.erase x).card = k - 1 := by
        rw [Finset.card_erase_of_mem hxD, hD_card]
      have hk_pos : 1 ≤ k := by
        rw [← hD_card]
        exact Finset.card_pos.2 ⟨x, hxD⟩
      omega
    -- Step 2: since V is nontrivial and G is connected, x has at least one neighbor y, and y ∉ D
    obtain ⟨w, hwx⟩ := exists_ne x
    have hex_y : ∃ y : V, y ∉ D ∧ G.Adj x y := by
      obtain ⟨p⟩ := hconn x w
      cases p with
      | nil => exact (hwx rfl).elim
      | @cons _ y _ hadj_xy _ =>
        refine ⟨y, ?_, hadj_xy⟩
        intro hyD
        exact hx_iso y hyD (G.ne_of_adj hadj_xy).symm hadj_xy.symm
    obtain ⟨y, hy_notD, hadj_xy⟩ := hex_y
    -- Step 3: swap x for y to form D' := insert y (D.erase x) ∈ MinDom with strictly larger internalEdgeScore!
    set D₀ := D.erase x
    set D' := insert y D₀
    have hy_notD₀ : y ∉ D₀ := fun h => hy_notD (Finset.mem_of_mem_erase h)
    have hD'_card : D'.card = k := by
      rw [Finset.card_insert_of_notMem hy_notD₀, Finset.card_erase_of_mem hxD, hD_card]
      have : 1 ≤ D.card := Finset.card_pos.2 ⟨x, hxD⟩
      omega
    have hD'_dom : IsDomSet G D' := by
      intro v
      by_cases hvD : v ∈ D
      · by_cases hvx : v = x
        · rw [hvx]
          exact Or.inr ⟨y, Finset.mem_insert_self y D₀, hadj_xy.symm⟩
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvx, hvD⟩))
      · by_cases hvy : v = y
        · rw [hvy]
          exact Or.inl (Finset.mem_insert_self y D₀)
        · rcases hD_dom v with hv_in | ⟨z, hzD, hadj_zv⟩
          · exact (hvD hv_in).elim
          · by_cases hzx : z = x
            · rw [hzx] at hadj_zv
              obtain ⟨x'', hx''D, hx''ne, hadj_x''v⟩ := hno v hvD hadj_zv
              exact Or.inr ⟨x'', Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hx''ne, hx''D⟩),
                hadj_x''v⟩
            · exact Or.inr ⟨z, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hzD⟩), hadj_zv⟩
    have hD'_mem : D' ∈ MinDom := by
      simp only [MinDom, DomAll, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hD'_dom, hD'_card⟩
    -- Compare internalEdgeScore G D = internalEdgeScore G D₀ < internalEdgeScore G D'
    have hscore_D :
        (D ×ˢ D).filter (fun p => G.Adj p.1 p.2) =
          (D₀ ×ˢ D₀).filter (fun p => G.Adj p.1 p.2) := by
      ext ⟨a, b⟩
      simp only [D₀, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
      constructor
      · rintro ⟨⟨haD, hbD⟩, hab⟩
        have hax : a ≠ x := fun h => by
          subst h
          have hbx : b ≠ a := (G.ne_of_adj hab).symm
          exact hx_iso b hbD hbx hab.symm
        have hbx : b ≠ x := fun h => by
          subst h
          exact hx_iso a haD hax hab
        exact ⟨⟨⟨hax, haD⟩, ⟨hbx, hbD⟩⟩, hab⟩
      · rintro ⟨⟨⟨_, haD⟩, ⟨_, hbD⟩⟩, hab⟩
        exact ⟨⟨haD, hbD⟩, hab⟩
    obtain ⟨x'', hx''D, hx''ne, hadj_x''y⟩ := hno y hy_notD hadj_xy
    have hx''D₀ : x'' ∈ D₀ := Finset.mem_erase.2 ⟨hx''ne, hx''D⟩
    have hsub_strict :
        (D₀ ×ˢ D₀).filter (fun p => G.Adj p.1 p.2) ⊂
          (D' ×ˢ D').filter (fun p => G.Adj p.1 p.2) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(x'', y), ?_, ?_⟩
        · simp only [D', Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨Finset.mem_insert_of_mem hx''D₀, Finset.mem_insert_self y D₀⟩, hadj_x''y⟩
        · simp only [Finset.mem_filter, Finset.mem_product, not_and]
          intro hmem _
          exact hy_notD₀ hmem.2
      · intro p hp
        simp only [D', Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨Finset.mem_insert_of_mem hp.1.1, Finset.mem_insert_of_mem hp.1.2⟩, hp.2⟩
    have hlt_score : internalEdgeScore G D < internalEdgeScore G D' := by
      unfold internalEdgeScore
      rw [hscore_D]
      exact Finset.card_lt_card hsub_strict
    have hle_score := hD_max D' hD'_mem
    omega

end BollobasCockayne

section Case2AllTwoLeaves

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any clique `C : Finset V` of `G` with `2 ≤ C.card`, `altSum G C = 1 - C.card ≠ 0`. -/
lemma altSum_ne_zero_of_clique (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hcard : 2 ≤ C.card)
    (hclq : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) :
    altSum G C ≠ 0 := by
  unfold altSum
  have hfilt :
      C.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)) =
        insert ∅ (C.image (fun v => ({v} : Finset V))) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hIC, hindI⟩
      by_cases h0 : I.card = 0
      · exact Or.inl (Finset.card_eq_zero.1 h0)
      · by_cases h1 : I.card = 1
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
          exact Or.inr ⟨v, hIC (Finset.mem_singleton_self v), rfl⟩
        · have h2 : 1 < I.card := by omega
          obtain ⟨u, huI, v, hvI, huv⟩ := Finset.one_lt_card.1 h2
          exact (hindI huI hvI huv (hclq u (hIC huI) v (hIC hvI) huv)).elim
    · rintro (rfl | ⟨v, hvC, rfl⟩)
      · refine ⟨Finset.empty_subset C, ?_⟩
        intro a ha; simp at ha
      · refine ⟨Finset.singleton_subset_iff.2 hvC, ?_⟩
        intro a ha b hb hab
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact (hab (ha.trans hb.symm)).elim
  rw [hfilt, Finset.sum_insert]
  · rw [Finset.sum_image]
    · simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
        Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
      omega
    · intro u _ v _ hEq
      exact Finset.singleton_injective hEq
  · simp only [Finset.mem_image, not_exists, not_and]
    intro v _
    exact Finset.singleton_ne_empty v

/-- **Case 2 (`k ≥ 2`, `∀ i, 2 ≤ l i`) Missing-Center-Edge Compensation Bound:**
Given `k ≥ 2` centers `x : Fin k → V` (`D = univ.image x`), external private neighbors
`y : Fin k → V` (`Y = univ.image y`), and pairwise disjoint nonempty extra-satellite sets
`E : Fin k → Finset V` (`E i` adjacent to `x i`, `l i = 1 + (E i).card`), we have
`1 + cliqueLeavesVal k l ≤ (univ.filter (fun S => altSum G S ≠ 0)).card`. -/
lemma case2_all_two_leaves_bound
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k)
    (x y : Fin k → V) (hx_inj : Function.Injective x)
    (hy_notD : ∀ i : Fin k, y i ∉ Finset.univ.image x)
    (hxy_adj : ∀ i : Fin k, G.Adj (x i) (y i))
    (hy_priv : ∀ i j : Fin k, j ≠ i → ¬ G.Adj (x j) (y i))
    (E : Fin k → Finset V)
    (hE_disj : ∀ i j : Fin k, i ≠ j → Disjoint (E i) (E j))
    (hE_notDY : ∀ i : Fin k, Disjoint (E i) (Finset.univ.image x ∪ Finset.univ.image y))
    (hE_adj : ∀ i : Fin k, ∀ w ∈ E i, G.Adj (x i) w)
    (hE_ne : ∀ i : Fin k, (E i).Nonempty) :
    1 + cliqueLeavesVal k (fun i => 1 + (E i).card) ≤
      (Finset.univ.filter (fun S : Finset V => altSum G S ≠ 0)).card := by
  classical
  -- Privacy automatically forces y to be injective!
  have hy_inj : Function.Injective y := by
    intro i j hij_eq
    by_contra hne
    have h1 : G.Adj (x i) (y j) := hij_eq ▸ hxy_adj i
    exact hy_priv j i hne h1
  set D := (Finset.univ : Finset (Fin k)).image x
  set Y := (Finset.univ : Finset (Fin k)).image y
  have hDY_disj : Disjoint D Y := by
    rw [Finset.disjoint_right]
    intro z hzY
    rcases Finset.mem_image.1 hzY with ⟨i, _, rfl⟩
    exact hy_notD i
  set Eall := (Finset.univ : Finset (Fin k)).biUnion E
  have hEall_disj_DY : Disjoint Eall (D ∪ Y) := by
    rw [Finset.disjoint_biUnion_left]
    intro i _
    exact hE_notDY i
  set NZ := Finset.univ.filter (fun S : Finset V => altSum G S ≠ 0)
  let b : Fin k → ℕ := fun i => 2 ^ (E i).card - 1
  set Miss := (Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p => p.1 < p.2 ∧ ¬ G.Adj (x p.1) (x p.2))
  -- Split NZ into three disjoint buckets by the number of blocks i with (S ∩ E i).Nonempty: 0, 1, or ≥ 2
  let eOcc : Finset V → Finset (Fin k) := fun S =>
    Finset.univ.filter (fun i : Fin k => (S ∩ E i).Nonempty)
  set NZ0 := NZ.filter (fun S => (eOcc S).card = 0)
  set NZ1 := NZ.filter (fun S => (eOcc S).card = 1)
  set NZ2 := NZ.filter (fun S => 2 ≤ (eOcc S).card)
  have hNZ_split : NZ0.card + NZ1.card + NZ2.card ≤ NZ.card := by
    have hdisj01 : Disjoint NZ0 NZ1 := by
      rw [Finset.disjoint_left]; intro S h0 h1
      simp only [NZ0, NZ1, Finset.mem_filter] at h0 h1; omega
    have hdisj01_2 : Disjoint (NZ0 ∪ NZ1) NZ2 := by
      rw [Finset.disjoint_left]; intro S h01 h2
      simp only [NZ0, NZ1, NZ2, Finset.mem_union, Finset.mem_filter] at h01 h2
      rcases h01 with h0 | h1 <;> omega
    have hsub : (NZ0 ∪ NZ1) ∪ NZ2 ⊆ NZ :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01] at hc
    exact hc
  -- Helper: S ⊆ D ∪ Y implies (eOcc S).card = 0
  have heOcc_zero_of_sub_DY : ∀ S : Finset V, S ⊆ D ∪ Y → (eOcc S).card = 0 := by
    intro S hS
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [eOcc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨w, hw⟩ := hi
    rcases Finset.mem_inter.1 hw with ⟨hwS, hwE⟩
    exact Finset.disjoint_left.1 (hE_notDY i) hwE (hS hwS)
  -- =========================================================================
  -- Bucket 0 (`NZ0`, `S ⊆ D ∪ Y`): Family 0 (`|S ∩ Y| = 0`) + Family 1 (`|S ∩ Y| = 1`)
  -- =========================================================================
  set Cliques := (Finset.univ : Finset (Finset (Fin k))).filter
    (fun I => ∀ p ∈ I, ∀ q ∈ I, p ≠ q → G.Adj (x p) (x q))
  -- Missing-edge union bound on non-cliques: Cliques.card + Miss.card * 2^(k - 2) ≥ 2^k
  have hCliques_lb : 2 ^ k ≤ Cliques.card + Miss.card * 2 ^ (k - 2) := by
    set NonClq := (Finset.univ : Finset (Finset (Fin k))).filter
      (fun I => ¬ (∀ p ∈ I, ∀ q ∈ I, p ≠ q → G.Adj (x p) (x q)))
    have hcomp : Cliques.card + NonClq.card = 2 ^ k := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Finset (Fin k))))
        (p := fun I : Finset (Fin k) => ∀ p ∈ I, ∀ q ∈ I, p ≠ q → G.Adj (x p) (x q))
      dsimp only [Cliques, NonClq]
      rw [h, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hcov : NonClq ⊆ Miss.biUnion
        (fun p => Finset.univ.filter (fun I : Finset (Fin k) => p.1 ∈ I ∧ p.2 ∈ I)) := by
      intro I hI
      simp only [NonClq, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      push_neg at hI
      rcases hI with ⟨p, hpI, q, hqI, hpq, hnadj⟩
      rcases lt_trichotomy p q with hlt | hEq | hgt
      · exact Finset.mem_biUnion.2 ⟨(p, q),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hnadj⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpI, hqI⟩⟩
      · exact (hpq hEq).elim
      · exact Finset.mem_biUnion.2 ⟨(q, p),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, fun h => hnadj h.symm⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hqI, hpI⟩⟩
    have hpair_card : ∀ p ∈ Miss,
        (Finset.univ.filter (fun I : Finset (Fin k) => p.1 ∈ I ∧ p.2 ∈ I)).card = 2 ^ (k - 2) := by
      intro p hp
      simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := ne_of_lt hp.1
      have hrem : ((Finset.univ \ ({p.1, p.2} : Finset (Fin k))).powerset).card = 2 ^ (k - 2) := by
        rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hne]
      rw [← hrem]
      refine Finset.card_bij (fun I _ => I \ {p.1, p.2}) ?_ ?_ ?_
      · intro I _
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ I) (Finset.Subset.refl _)
      · intro I₁ h₁ I₂ h₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hs₁ : ({p.1, p.2} : Finset (Fin k)) ⊆ I₁ := by
          intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact h₁.1
          · rw [Finset.mem_singleton.1 hz]; exact h₁.2
        have hs₂ : ({p.1, p.2} : Finset (Fin k)) ⊆ I₂ := by
          intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact h₂.1
          · rw [Finset.mem_singleton.1 hz]; exact h₂.2
        rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, hEq]
      · intro K hK
        have hdisjK : Disjoint K ({p.1, p.2} : Finset (Fin k)) :=
          disjoint_sdiff_self_left.mono_left (Finset.mem_powerset.1 hK)
        refine ⟨K ∪ {p.1, p.2}, ?_, Finset.union_sdiff_cancel_right hdisjK⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_union_right K (by simp), Finset.mem_union_right K (by simp)⟩
    have hub_non : NonClq.card ≤ Miss.card * 2 ^ (k - 2) := by
      calc
        NonClq.card ≤ (Miss.biUnion _).card := Finset.card_le_card hcov
        _ ≤ ∑ p ∈ Miss, (Finset.univ.filter (fun I : Finset (Fin k) => p.1 ∈ I ∧ p.2 ∈ I)).card :=
          Finset.card_biUnion_le
        _ = ∑ _p ∈ Miss, 2 ^ (k - 2) := Finset.sum_congr rfl hpair_card
        _ = Miss.card * 2 ^ (k - 2) := by simp
    omega
  -- Filter Cliques to ValidF0 := Cliques.filter (fun I => I.card ≠ 1) (removes the k singletons!)
  set ValidF0 := Cliques.filter (fun I => I.card ≠ 1)
  have hValidF0_card : Cliques.card ≤ ValidF0.card + k := by
    have hsplit_c : ValidF0.card + (Cliques.filter (fun I => ¬ (I.card ≠ 1))).card = Cliques.card :=
      Finset.card_filter_add_card_filter_not (s := Cliques) (fun I => I.card ≠ 1)
    have hsing_le : (Cliques.filter (fun I => ¬ (I.card ≠ 1))).card ≤ k := by
      calc
        (Cliques.filter (fun I => ¬ (I.card ≠ 1))).card
          ≤ ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))).card := by
            refine Finset.card_le_card (fun I hI => ?_)
            simp only [Finset.mem_filter, not_not] at hI
            obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hI.2
            exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
        _ = k := by
            rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
              Finset.card_univ, Fintype.card_fin]
    omega
  have hFam0_le : ValidF0.card ≤ (NZ0.filter (fun S => (S ∩ Y).card = 0)).card := by
    refine Finset.card_le_card_of_injOn (fun I => I.image x) ?_ ?_
    · intro I hI
      simp only [ValidF0, Cliques, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      have hsubD : I.image x ⊆ D := Finset.image_subset_image (Finset.subset_univ I)
      have hsubDY : I.image x ⊆ D ∪ Y := hsubD.trans Finset.subset_union_left
      have hinterY : (I.image x) ∩ Y = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.1 (hDY_disj.mono_left hsubD)
      simp only [NZ0, NZ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, heOcc_zero_of_sub_DY _ hsubDY⟩, by rw [hinterY]; simp⟩
      by_cases h0 : I.card = 0
      · rw [Finset.card_eq_zero.1 h0]; simp
      · have h2 : 2 ≤ (I.image x).card := by
          rw [Finset.card_image_of_injective I hx_inj]
          have := hI.2; omega
        refine altSum_ne_zero_of_clique G (I.image x) h2 (fun u hu v hv huv => ?_)
        rcases Finset.mem_image.1 hu with ⟨p, hpI, rfl⟩
        rcases Finset.mem_image.1 hv with ⟨q, hqI, rfl⟩
        exact hI.1 p hpI q hqI (fun hEq => huv (hEq ▸ rfl))
    · intro I₁ _ I₂ _ hEq
      dsimp only at hEq
      ext i
      constructor
      · intro hi
        have : x i ∈ I₂.image x := hEq ▸ Finset.mem_image_of_mem x hi
        rcases Finset.mem_image.1 this with ⟨j, hj, hxj⟩
        exact hx_inj hxj ▸ hj
      · intro hi
        have : x i ∈ I₁.image x := hEq.symm ▸ Finset.mem_image_of_mem x hi
        rcases Finset.mem_image.1 this with ⟨j, hj, hxj⟩
        exact hx_inj hxj ▸ hj
  -- Family 1 (`|S ∩ Y| = 1`): pairs (i, K) with K ⊆ (univ.erase i) and ∀ j ∈ K, G.Adj (x i) (x j)
  set ValidF1 := (Finset.univ : Finset (Fin k)).sigma
    (fun i => ((Finset.univ.erase i : Finset (Fin k)).powerset).filter
      (fun K => ∀ j ∈ K, G.Adj (x i) (x j)))
  have hValidF1_lb : k * 2 ^ (k - 1) ≤ ValidF1.card + 2 * Miss.card * 2 ^ (k - 2) := by
    set AllF1 := (Finset.univ : Finset (Fin k)).sigma
      (fun i => (Finset.univ.erase i : Finset (Fin k)).powerset)
    have hAllF1_card : AllF1.card = k * 2 ^ (k - 1) := by
      simp [AllF1, Finset.card_sigma, Finset.card_powerset,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    set BadF1 := AllF1.filter (fun item => ¬ (∀ j ∈ item.2, G.Adj (x item.1) (x j)))
    have hValid_eq : ValidF1 = AllF1.filter (fun item => ∀ j ∈ item.2, G.Adj (x item.1) (x j)) := by
      ext ⟨i, K⟩
      simp [ValidF1, AllF1]
    have hcomp1 : ValidF1.card + BadF1.card = k * 2 ^ (k - 1) := by
      rw [hValid_eq, ← hAllF1_card]
      exact Finset.card_filter_add_card_filter_not (s := AllF1) _
    -- Bound BadF1 via ordered missing pairs OrdMiss (card = 2 * Miss.card)
    set OrdMiss := (Finset.univ : Finset (Fin k × Fin k)).filter
      (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj (x p.1) (x p.2))
    have hOrd_card : OrdMiss.card = 2 * Miss.card := by
      set MissSwap := Miss.image Prod.swap
      have hdisj_ms : Disjoint Miss MissSwap := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.1 hp2 with ⟨q, hq, hEq⟩
        simp only [Miss, Finset.mem_filter] at hp1 hq
        have h1 : q.2 = p.1 := congrArg Prod.fst hEq
        have h2 : q.1 = p.2 := congrArg Prod.snd hEq
        have hp_lt := hp1.2.1; have hq_lt := hq.2.1
        rw [h1, h2] at hq_lt
        exact lt_asymm hp_lt hq_lt
      have hunion_ms : OrdMiss = Miss ∪ MissSwap := by
        ext ⟨a, b⟩
        simp only [OrdMiss, Miss, MissSwap, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hab, hnadj⟩
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact Or.inl ⟨hlt, hnadj⟩
          · exact Or.inr ⟨b, a, ⟨hgt, fun h => hnadj h.symm⟩, rfl, rfl⟩
        · rintro (⟨hlt, hnadj⟩ | ⟨q1, q2, ⟨hlt, hnadj⟩, rfl, rfl⟩)
          · exact ⟨ne_of_lt hlt, hnadj⟩
          · exact ⟨(ne_of_lt hlt).symm, fun h => hnadj h.symm⟩
      rw [hunion_ms, Finset.card_union_of_disjoint hdisj_ms,
        Finset.card_image_of_injective Miss Prod.swap_injective]
      ring
    have hBad_cov : BadF1 ⊆ OrdMiss.biUnion
        (fun p => ((Finset.univ.erase p.1 : Finset (Fin k)).powerset.filter (fun K => p.2 ∈ K)).map
          ⟨fun K => ⟨p.1, K⟩, fun K₁ K₂ h => (Sigma.mk.inj_iff.1 h).2.eq⟩) := by
      rintro ⟨i, K⟩ hitem
      simp only [BadF1, AllF1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
        true_and, Finset.mem_powerset] at hitem
      rcases hitem with ⟨hK_sub, hnot⟩
      push_neg at hnot
      rcases hnot with ⟨j, hjK, hnadj⟩
      have hij : i ≠ j := (Finset.mem_erase.1 (hK_sub hjK)).1.symm
      refine Finset.mem_biUnion.2 ⟨(i, j),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, hnadj⟩, ?_⟩
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hK_sub, hjK⟩, rfl⟩
    have hOrd_slice : ∀ p ∈ OrdMiss,
        (((Finset.univ.erase p.1 : Finset (Fin k)).powerset.filter (fun K => p.2 ∈ K)).map
          ⟨fun K => (⟨p.1, K⟩ : Σ _ : Fin k, Finset (Fin k)),
            fun K₁ K₂ h => (Sigma.mk.inj_iff.1 h).2.eq⟩).card = 2 ^ (k - 2) := by
      intro p hp
      rw [Finset.card_map]
      simp only [OrdMiss, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp2_mem : p.2 ∈ (Finset.univ.erase p.1 : Finset (Fin k)) :=
        Finset.mem_erase.2 ⟨hp.1.symm, Finset.mem_univ _⟩
      have hrem : ((((Finset.univ.erase p.1).erase p.2 : Finset (Fin k))).powerset).card = 2 ^ (k - 2) := by
        rw [Finset.card_powerset, Finset.card_erase_of_mem hp2_mem,
          Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
        have hk_sub : k - 1 - 1 = k - 2 := by omega
        rw [hk_sub]
      rw [← hrem]
      refine Finset.card_bij (fun K _ => K.erase p.2) ?_ ?_ ?_
      · intro K hK
        simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
        exact Finset.erase_subset_erase p.2 hK.1
      · intro K₁ h₁ K₂ h₂ hEq
        simp only [Finset.mem_filter] at h₁ h₂
        rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hEq]
      · intro L hL
        have hp2_notL : p.2 ∉ L := fun h =>
          (Finset.mem_erase.1 (Finset.mem_powerset.1 hL h)).1 rfl
        refine ⟨insert p.2 L, ?_, Finset.erase_insert hp2_notL⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.2 ⟨hp2_mem,
          (Finset.mem_powerset.1 hL).trans (Finset.erase_subset _ _)⟩,
          Finset.mem_insert_self p.2 L⟩
    have hBad_ub : BadF1.card ≤ 2 * Miss.card * 2 ^ (k - 2) := by
      calc
        BadF1.card ≤ (OrdMiss.biUnion _).card := Finset.card_le_card hBad_cov
        _ ≤ ∑ p ∈ OrdMiss, _ := Finset.card_biUnion_le
        _ = ∑ _p ∈ OrdMiss, 2 ^ (k - 2) := Finset.sum_congr rfl hOrd_slice
        _ = OrdMiss.card * 2 ^ (k - 2) := by simp
        _ = 2 * Miss.card * 2 ^ (k - 2) := by rw [hOrd_card]
    omega
  -- Map ValidF1 injectively into NZ0.filter (fun S => (S ∩ Y).card = 1)
  let mkF1 : (Σ _ : Fin k, Finset (Fin k)) → Finset V :=
    fun item => insert (y item.1) (insert (x item.1) (item.2.image x))
  have hFam1_le : ValidF1.card ≤ (NZ0.filter (fun S => (S ∩ Y).card = 1)).card := by
    refine Finset.card_le_card_of_injOn mkF1 ?_ ?_
    · rintro ⟨i, K⟩ hitem
      simp only [ValidF1, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powerset] at hitem
      rcases hitem with ⟨hK_er, hK_adj⟩
      set S := insert (y i) (insert (x i) (K.image x))
      have hD_part : insert (x i) (K.image x) ⊆ D := by
        refine Finset.insert_subset_iff.2 ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), ?_⟩
        exact Finset.image_subset_image (Finset.subset_univ K)
      have hS_sub_DY : S ⊆ D ∪ Y := by
        refine Finset.insert_subset_iff.2 ⟨Finset.mem_union_right D
          (Finset.mem_image_of_mem y (Finset.mem_univ i)), hD_part.trans Finset.subset_union_left⟩
      have hy_not_Dpart : y i ∉ insert (x i) (K.image x) :=
        fun h => hy_notD i (hD_part h)
      have hx_not_Kx : x i ∉ K.image x := by
        intro h
        rcases Finset.mem_image.1 h with ⟨j, hjK, hxj⟩
        exact (Finset.mem_erase.1 (hK_er hjK)).1 (hx_inj hxj)
      have hinterY : S ∩ Y = {y i} := by
        ext z
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hzin, hzY⟩
          · rfl
          · exact (Finset.disjoint_left.1 hDY_disj (hD_part (Finset.mem_insert.2 hzin)) hzY).elim
        · rintro rfl
          exact ⟨Or.inl rfl, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
      -- Evaluate altSum G S = -1 ≠ 0 via two steps of altSum_erase_sub!
      have halt_S : altSum G S = -1 := by
        rw [altSum_erase_sub G S (Finset.mem_insert_self (y i) _)]
        rw [Finset.erase_insert hy_not_Dpart]
        have hfilt_y :
            ((insert (x i) (K.image x)).filter (fun u => ¬ G.Adj (y i) u)) = K.image x := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | huK, hnadj⟩
            · exact (hnadj (hxy_adj i).symm).elim
            · exact huK
          · intro huK
            rcases Finset.mem_image.1 huK with ⟨j, hjK, rfl⟩
            have hji : j ≠ i := (Finset.mem_erase.1 (hK_er hjK)).1
            exact ⟨Or.inr huK, fun hadj => hy_priv i j hji hadj.symm⟩
        rw [hfilt_y]
        rw [altSum_erase_sub G (insert (x i) (K.image x)) (Finset.mem_insert_self (x i) _)]
        rw [Finset.erase_insert hx_not_Kx]
        have hfilt_x : ((K.image x).filter (fun u => ¬ G.Adj (x i) u)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          rcases Finset.mem_filter.1 hu with ⟨huK, hnadj⟩
          rcases Finset.mem_image.1 huK with ⟨j, hjK, rfl⟩
          exact hnadj (hK_adj j hjK)
        rw [hfilt_x, altSum_empty]
        ring
      simp only [NZ0, NZ, mkF1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨by dsimp [S] at halt_S; rw [halt_S]; decide,
        heOcc_zero_of_sub_DY S hS_sub_DY⟩, by dsimp [S] at hinterY; rw [hinterY]; simp⟩
    · rintro ⟨i₁, K₁⟩ h₁ ⟨i₂, K₂⟩ h₂ hEq
      simp only [ValidF1, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
      dsimp [mkF1] at hEq
      have hD₁ : insert (x i₁) (K₁.image x) ⊆ D :=
        Finset.insert_subset_iff.2 ⟨Finset.mem_image_of_mem x (Finset.mem_univ _),
          Finset.image_subset_image (Finset.subset_univ _)⟩
      have hD₂ : insert (x i₂) (K₂.image x) ⊆ D :=
        Finset.insert_subset_iff.2 ⟨Finset.mem_image_of_mem x (Finset.mem_univ _),
          Finset.image_subset_image (Finset.subset_univ _)⟩
      have hy_eq : y i₁ = y i₂ := by
        have hmem : y i₁ ∈ insert (y i₂) (insert (x i₂) (K₂.image x)) :=
          hEq ▸ Finset.mem_insert_self (y i₁) _
        rcases Finset.mem_insert.1 hmem with hyy | hyD₂
        · exact hyy
        · exact (hy_notD i₁ (hD₂ hyD₂)).elim
      have hi_eq : i₁ = i₂ := hy_inj hy_eq
      cases hi_eq
      have hK_eq : K₁ = K₂ := by
        ext j
        by_cases hji : j = i₁
        · rw [hji]
          have hn1 : i₁ ∉ K₁ := fun h => (Finset.mem_erase.1 (h₁.1 h)).1 rfl
          have hn2 : i₁ ∉ K₂ := fun h => (Finset.mem_erase.1 (h₂.1 h)).1 rfl
          simp [hn1, hn2]
        · constructor
          · intro hj1
            have hmem : x j ∈ insert (y i₁) (insert (x i₁) (K₂.image x)) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hj1))
            rcases Finset.mem_insert.1 hmem with hxy | hx2
            · exact (hy_notD i₁ (hxy ▸ Finset.mem_image_of_mem x (Finset.mem_univ j))).elim
            · rcases Finset.mem_insert.1 hx2 with hxx | hK2
              · exact (hji (hx_inj hxx)).elim
              · rcases Finset.mem_image.1 hK2 with ⟨j', hj'K2, hxj'⟩
                exact hx_inj hxj' ▸ hj'K2
          · intro hj2
            have hmem : x j ∈ insert (y i₁) (insert (x i₁) (K₁.image x)) :=
              hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hj2))
            rcases Finset.mem_insert.1 hmem with hxy | hx1
            · exact (hy_notD i₁ (hxy ▸ Finset.mem_image_of_mem x (Finset.mem_univ j))).elim
            · rcases Finset.mem_insert.1 hx1 with hxx | hK1
              · exact (hji (hx_inj hxx)).elim
              · rcases Finset.mem_image.1 hK1 with ⟨j', hj'K1, hxj'⟩
                exact hx_inj hxj' ▸ hj'K1
      cases hK_eq
      rfl
  have hNZ0_lb : 2 ^ k + k * 2 ^ (k - 1) ≤ NZ0.card + k + 3 * (Miss.card * 2 ^ (k - 2)) := by
    have hdisjF01 :
        Disjoint (NZ0.filter (fun S => (S ∩ Y).card = 0))
          (NZ0.filter (fun S => (S ∩ Y).card = 1)) := by
      rw [Finset.disjoint_left]; intro S h0 h1
      simp only [Finset.mem_filter] at h0 h1; omega
    have hsub01 :
        NZ0.filter (fun S => (S ∩ Y).card = 0) ∪
          NZ0.filter (fun S => (S ∩ Y).card = 1) ⊆ NZ0 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hsub01
    rw [Finset.card_union_of_disjoint hdisjF01] at hc
    have h2m : 2 * Miss.card * 2 ^ (k - 2) = 2 * (Miss.card * 2 ^ (k - 2)) := by ring
    rw [h2m] at hValidF1_lb
    omega
  -- =========================================================================
  -- Shared Projection Helper for any independent seed `I₀ ⊆ D` and extra set `W ⊆ Eall`
  -- where every `w ∈ W` is adjacent to some `u ∈ I₀` and `|I₀| ≤ k`:
  -- produces `2 ^ k` distinct elements `S ∈ NZ` with `S ∩ Eall = W`!
  -- =========================================================================
  have hExtraFiber : ∀ (I₀ W : Finset V),
      I₀ ⊆ D → G.IsIndepSet (I₀ : Set V) →
      W ⊆ Eall → (∀ w ∈ W, ∃ u ∈ I₀, G.Adj u w) →
      2 ^ k ≤ (NZ.filter (fun S => S ∩ Eall = W)).card := by
    intro I₀ W hI₀D hind₀ hWE hw_adj
    set U_W := (D ∪ Y) ∪ W
    have hI₀_UW : I₀ ⊆ U_W := hI₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    obtain ⟨A, hI₀A, hAUW, hindA, hmaxA⟩ := exists_mis_superset G U_W I₀ hI₀_UW hind₀
    set C := U_W \ A
    have hW_sub_C : W ⊆ C := by
      intro w hw
      obtain ⟨u, huI₀, hadj_uw⟩ := hw_adj w hw
      refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hw, fun hwA => ?_⟩
      exact hindA (hI₀A huI₀) hwA (G.ne_of_adj hadj_uw) hadj_uw
    set C₀ := C \ W
    -- Show k ≤ C₀.card: each pair {x i, y i} is disjoint from W and cannot lie wholly in A!
    have hk_le_C₀ : k ≤ C₀.card := by
      have hk_univ : ((Finset.univ : Finset (Fin k))).card = k := by simp
      rw [← hk_univ]
      refine Finset.card_le_card_of_injOn
        (fun i : Fin k => if x i ∈ A then y i else x i) ?_ ?_
      · intro i _
        simp only [C₀, C, Finset.mem_coe, Finset.mem_sdiff]
        by_cases hxiA : x i ∈ A
        · simp only [if_pos hxiA]
          have hy_UW : y i ∈ U_W := Finset.mem_union_left W
            (Finset.mem_union_right D (Finset.mem_image_of_mem y (Finset.mem_univ i)))
          have hy_notA : y i ∉ A := fun hyA =>
            hindA hxiA hyA (G.ne_of_adj (hxy_adj i)) (hxy_adj i)
          have hy_notW : y i ∉ W := fun hyW =>
            Finset.disjoint_left.1 hEall_disj_DY (hWE hyW)
              (Finset.mem_union_right D (Finset.mem_image_of_mem y (Finset.mem_univ i)))
          exact ⟨⟨hy_UW, hy_notA⟩, hy_notW⟩
        · simp only [if_neg hxiA]
          have hx_UW : x i ∈ U_W := Finset.mem_union_left W
            (Finset.mem_union_left Y (Finset.mem_image_of_mem x (Finset.mem_univ i)))
          have hx_notW : x i ∉ W := fun hxW =>
            Finset.disjoint_left.1 hEall_disj_DY (hWE hxW)
              (Finset.mem_union_left Y (Finset.mem_image_of_mem x (Finset.mem_univ i)))
          exact ⟨⟨hx_UW, hxiA⟩, hx_notW⟩
      · intro i₁ _ i₂ _ hEq
        dsimp at hEq
        by_cases h1 : x i₁ ∈ A <;> by_cases h2 : x i₂ ∈ A
        · simp only [if_pos h1, if_pos h2] at hEq
          exact hy_inj hEq
        · simp only [if_pos h1, if_neg h2] at hEq
          exact (hy_notD i₁ (hEq ▸ Finset.mem_image_of_mem x (Finset.mem_univ i₂))).elim
        · simp only [if_neg h1, if_pos h2] at hEq
          exact (hy_notD i₂ (hEq.symm ▸ Finset.mem_image_of_mem x (Finset.mem_univ i₁))).elim
        · simp only [if_neg h1, if_neg h2] at hEq
          exact hx_inj hEq
    -- For each R₀ ∈ C₀.powerset, project R := W ∪ R₀ ⊆ C to get S = R ∪ T ∈ NZ with S ∩ Eall = W and (S \ A) \ W = R₀
    have hEach : ∀ R₀ ∈ C₀.powerset,
        ∃ S ∈ NZ.filter (fun S => S ∩ Eall = W), (S \ A) \ W = R₀ := by
      intro R₀ hR₀
      have hR₀_C₀ : R₀ ⊆ C₀ := Finset.mem_powerset.1 hR₀
      set R := W ∪ R₀
      have hR_sub_C : R ⊆ C := Finset.union_subset hW_sub_C (hR₀_C₀.trans Finset.sdiff_subset)
      have hproj := sum_coeff_mis_projection G U_W A R hAUW hR_sub_C hindA hmaxA
      have hne : (-1 : ℤ) ^ R.card ≠ 0 := pow_ne_zero _ (by decide)
      rw [← hproj] at hne
      obtain ⟨T, hTA_pow, hnzT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hTA : T ⊆ A := Finset.mem_powerset.1 hTA_pow
      set S := R ∪ T
      have hS_UW : S ⊆ U_W := Finset.union_subset (hR_sub_C.trans Finset.sdiff_subset) (hTA.trans hAUW)
      refine ⟨S, ?_, ?_⟩
      · simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(coeff_ne_zero_iff G S).1 hnzT, ?_⟩
        ext z
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hzS, hzE⟩
          rcases Finset.mem_union.1 (hS_UW hzS) with hzDY | hzW
          · exact (Finset.disjoint_left.1 hEall_disj_DY hzE hzDY).elim
          · exact hzW
        · intro hzW
          exact ⟨Finset.mem_union_left T (Finset.mem_union_left R₀ hzW), hWE hzW⟩
      · have hdRA : Disjoint R A := disjoint_sdiff_self_left.mono_left hR_sub_C
        have hdRT : Disjoint R T := hdRA.mono_right hTA
        have hSA : S \ A = R := by
          ext z
          simp only [S, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzR | hzT, hnotA⟩
            · exact hzR
            · exact (hnotA (hTA hzT)).elim
          · intro hzR
            exact ⟨Or.inl hzR, fun hzA => Finset.disjoint_left.1 hdRA hzR hzA⟩
        have hdWR₀ : Disjoint W R₀ := disjoint_sdiff_self_right.mono_right hR₀_C₀
        rw [hSA]
        exact Finset.union_sdiff_cancel_left hdWR₀
    choose f hf_mem hf_inv using hEach
    have hpow_le : 2 ^ k ≤ C₀.powerset.card := by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hk_le_C₀
    refine le_trans hpow_le (Finset.card_le_card_of_injOn
      (fun R₀ => if h : R₀ ∈ C₀.powerset then f R₀ h else ∅) ?_ ?_)
    · intro R₀ hR₀
      simp only [Finset.mem_coe] at hR₀ ⊢
      rw [dif_pos hR₀]
      exact hf_mem R₀ hR₀
    · intro R₁ h₁ R₂ h₂ hEq
      simp only [Finset.mem_coe] at h₁ h₂
      dsimp only at hEq
      rw [dif_pos h₁, dif_pos h₂] at hEq
      rw [← hf_inv R₁ h₁, ← hf_inv R₂ h₂, hEq]
  -- =========================================================================
  -- Bucket 1 (`NZ1`): single-block nonempty subsets W ⊆ E i give 2^k * ∑ i, b i
  -- =========================================================================
  set SingleIdx := (Finset.univ : Finset (Fin k)).sigma (fun i => (E i).powerset.erase ∅)
  have hSingle_card : SingleIdx.card = ∑ i : Fin k, b i := by
    simp only [SingleIdx, b, Finset.card_sigma,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  have hNZ1_lb : 2 ^ k * ∑ i : Fin k, b i ≤ NZ1.card := by
    have hsub1 :
        SingleIdx.biUnion (fun item => NZ.filter (fun S => S ∩ Eall = item.2)) ⊆ NZ1 := by
      intro S hS
      rcases Finset.mem_biUnion.1 hS with ⟨⟨i, W⟩, hitem, hSW⟩
      simp only [SingleIdx, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_powerset] at hitem
      simp only [ Finset.mem_filter] at hSW
      have heOcc_eq : eOcc S = {i} := by
        ext j
        simp only [eOcc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hSEj : S ∩ E j = (S ∩ Eall) ∩ E j := by
          ext z; simp only [Finset.mem_inter]
          refine ⟨fun ⟨hzS, hzEj⟩ => ⟨⟨hzS, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hzEj⟩⟩, hzEj⟩,
            fun ⟨⟨hzS, _⟩, hzEj⟩ => ⟨hzS, hzEj⟩⟩
        rw [hSEj, hSW.2]
        constructor
        · rintro ⟨w, hw⟩
          rcases Finset.mem_inter.1 hw with ⟨hwW, hwEj⟩
          by_contra hne_ji
          exact Finset.disjoint_left.1 (hE_disj i j (Ne.symm hne_ji)) (hitem.2 hwW) hwEj
        · rintro rfl
          obtain ⟨w, hwW⟩ := Finset.nonempty_iff_ne_empty.2 hitem.1
          exact ⟨w, Finset.mem_inter.2 ⟨hwW, hitem.2 hwW⟩⟩
      exact Finset.mem_filter.2 ⟨hSW.1, by rw [heOcc_eq]; simp⟩
    have hdisj_sing :
        ∀ a ∈ SingleIdx, ∀ c ∈ SingleIdx, a ≠ c →
          Disjoint (NZ.filter (fun S => S ∩ Eall = a.2))
            (NZ.filter (fun S => S ∩ Eall = c.2)) := by
      rintro ⟨i₁, W₁⟩ h₁ ⟨i₂, W₂⟩ h₂ hne
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hW_eq : W₁ = W₂ := hS₁.2.symm.trans hS₂.2
      simp only [SingleIdx, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_powerset] at h₁ h₂
      obtain ⟨w, hw₁⟩ := Finset.nonempty_iff_ne_empty.2 h₁.1
      have hi_eq : i₁ = i₂ := by
        by_contra hij
        exact Finset.disjoint_left.1 (hE_disj i₁ i₂ hij) (h₁.2 hw₁) (h₂.2 (hW_eq ▸ hw₁))
      subst hi_eq hW_eq
      exact hne rfl
    have hc := Finset.card_le_card hsub1
    rw [Finset.card_biUnion hdisj_sing] at hc
    have hfib : ∀ item ∈ SingleIdx,
        2 ^ k ≤ (NZ.filter (fun S => S ∩ Eall = item.2)).card := by
      rintro ⟨i, W⟩ hitem
      simp only [SingleIdx, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_powerset] at hitem
      refine hExtraFiber {x i} W
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem x (Finset.mem_univ i))) ?_
        (hitem.2.trans (Finset.subset_biUnion_of_mem E (Finset.mem_univ i))) ?_
      · intro a ha b hb hab
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact (hab (ha.trans hb.symm)).elim
      · intro w hw
        exact ⟨x i, Finset.mem_singleton_self (x i), hE_adj i w (hitem.2 hw)⟩
    calc
      2 ^ k * ∑ i : Fin k, b i = SingleIdx.card * 2 ^ k := by rw [hSingle_card, mul_comm]
      _ = ∑ _item ∈ SingleIdx, 2 ^ k := by simp
      _ ≤ ∑ item ∈ SingleIdx, (NZ.filter (fun S => S ∩ Eall = item.2)).card :=
        Finset.sum_le_sum hfib
      _ ≤ NZ1.card := hc
  -- =========================================================================
  -- Bucket 2 (`NZ2`): one designated pair W_p = {w₀ p.1, w₀ p.2} per missing edge p ∈ Miss gives Miss.card * 2^k
  -- =========================================================================
  let w₀ : Fin k → V := fun i => (hE_ne i).choose
  have hw₀_mem : ∀ i : Fin k, w₀ i ∈ E i := fun i => (hE_ne i).choose_spec
  let Wpair : Fin k × Fin k → Finset V := fun p => {w₀ p.1, w₀ p.2}
  have hNZ2_lb : Miss.card * 2 ^ k ≤ NZ2.card := by
    have hsub2 :
        Miss.biUnion (fun p => NZ.filter (fun S => S ∩ Eall = Wpair p)) ⊆ NZ2 := by
      intro S hS
      rcases Finset.mem_biUnion.1 hS with ⟨p, hp, hSW⟩
      simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter] at hSW
      have hp1_occ : p.1 ∈ eOcc S := by
        simp only [eOcc, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨w₀ p.1, Finset.mem_inter.2 ⟨?_, hw₀_mem p.1⟩⟩
        have : w₀ p.1 ∈ S ∩ Eall := by rw [hSW.2]; simp [Wpair]
        exact (Finset.mem_inter.1 this).1
      have hp2_occ : p.2 ∈ eOcc S := by
        simp only [eOcc, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨w₀ p.2, Finset.mem_inter.2 ⟨?_, hw₀_mem p.2⟩⟩
        have : w₀ p.2 ∈ S ∩ Eall := by rw [hSW.2]; simp [Wpair]
        exact (Finset.mem_inter.1 this).1
      have h2_le : 2 ≤ (eOcc S).card := by
        have hpair_sub : ({p.1, p.2} : Finset (Fin k)) ⊆ eOcc S := by
          intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hp1_occ
          · rw [Finset.mem_singleton.1 hz]; exact hp2_occ
        have hc := Finset.card_le_card hpair_sub
        rw [Finset.card_pair (ne_of_lt hp.1)] at hc
        exact hc
      exact Finset.mem_filter.2 ⟨hSW.1, h2_le⟩
    have hdisj_miss :
        ∀ p ∈ Miss, ∀ q ∈ Miss, p ≠ q →
          Disjoint (NZ.filter (fun S => S ∩ Eall = Wpair p))
            (NZ.filter (fun S => S ∩ Eall = Wpair q)) := by
      intro p hp q hq hpq
      rw [Finset.disjoint_left]
      intro S hSp hSq
      simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      simp only [Finset.mem_filter] at hSp hSq
      have hW_eq : Wpair p = Wpair q := hSp.2.symm.trans hSq.2
      -- Recover {p.1, p.2} = {q.1, q.2} from Wpair p = Wpair q using disjointness of E!
      have h1 : w₀ p.1 ∈ Wpair q := hW_eq ▸ (by simp [Wpair])
      have h2 : w₀ p.2 ∈ Wpair q := hW_eq ▸ (by simp [Wpair])
      have hidx : ∀ a b : Fin k, w₀ a = w₀ b → a = b := by
        intro a b hab
        by_contra hne
        exact Finset.disjoint_left.1 (hE_disj a b hne) (hw₀_mem a) (hab ▸ hw₀_mem b)
      have hp1_in : p.1 = q.1 ∨ p.1 = q.2 := by
        rcases Finset.mem_insert.1 h1 with h | h
        · exact Or.inl (hidx _ _ h)
        · exact Or.inr (hidx _ _ (Finset.mem_singleton.1 h))
      have hp2_in : p.2 = q.1 ∨ p.2 = q.2 := by
        rcases Finset.mem_insert.1 h2 with h | h
        · exact Or.inl (hidx _ _ h)
        · exact Or.inr (hidx _ _ (Finset.mem_singleton.1 h))
      have hpeq : p = q := by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        dsimp at hp hq hp1_in hp2_in
        rcases hp1_in with h1a | h1b <;> rcases hp2_in with h2a | h2b
        · have hp' := hp.1; rw [h1a, h2a] at hp'
          exact (lt_irrefl _ hp').elim
        · exact Prod.ext h1a h2b
        · have hp' := hp.1; rw [h1b, h2a] at hp'
          exact (lt_asymm hq.1 hp').elim
        · have hp' := hp.1; rw [h1b, h2b] at hp'
          exact (lt_irrefl _ hp').elim
      exact hpq hpeq
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_biUnion hdisj_miss] at hc
    have hfib2 : ∀ p ∈ Miss,
        2 ^ k ≤ (NZ.filter (fun S => S ∩ Eall = Wpair p)).card := by
      intro p hp
      simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine hExtraFiber {x p.1, x p.2} (Wpair p) ?_ ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_image_of_mem x (Finset.mem_univ _)
        · rw [Finset.mem_singleton.1 hz]
          exact Finset.mem_image_of_mem x (Finset.mem_univ _)
      · intro a ha b_v hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hp.2
        · exact fun h => hp.2 h.symm
        · exact (hab rfl).elim
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, hw₀_mem p.1⟩
        · rw [Finset.mem_singleton.1 hz]
          exact Finset.mem_biUnion.2 ⟨p.2, Finset.mem_univ _, hw₀_mem p.2⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨x p.1, by simp, hE_adj p.1 (w₀ p.1) (hw₀_mem p.1)⟩
        · rw [Finset.mem_singleton.1 hz]
          exact ⟨x p.2, by simp, hE_adj p.2 (w₀ p.2) (hw₀_mem p.2)⟩
    calc
      Miss.card * 2 ^ k = ∑ _p ∈ Miss, 2 ^ k := by simp
      _ ≤ ∑ p ∈ Miss, (NZ.filter (fun S => S ∩ Eall = Wpair p)).card :=
        Finset.sum_le_sum hfib2
      _ ≤ NZ2.card := hc
  -- =========================================================================
  -- Combine NZ0 + NZ1 + NZ2 and rewrite in terms of cliqueLeavesVal k (fun i => 1 + (E i).card)!
  -- =========================================================================
  unfold cliqueLeavesVal
  have h2k_4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have : k = (k - 2) + 2 := by omega
    nth_rw 1 [this]; rw [pow_add]; ring
  have h2k_2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    nth_rw 1 [this]; rw [pow_succ]; ring
  have hleaf_ident :
      k * 2 ^ (k - 1) + 2 ^ k * ∑ i : Fin k, b i =
        2 ^ (k - 1) * ∑ i : Fin k, (2 ^ (1 + (E i).card) - 1) := by
    rw [h2k_2]
    have hmul : 2 * 2 ^ (k - 1) * ∑ i : Fin k, b i = 2 ^ (k - 1) * (2 * ∑ i : Fin k, b i) := by
      ring
    rw [hmul]
    have hk_sum : k * 2 ^ (k - 1) = 2 ^ (k - 1) * ∑ _i : Fin k, 1 := by
      simp [mul_comm]
    rw [hk_sum, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [b]
    have hp : 1 ≤ 2 ^ (E i).card := Nat.one_le_pow _ 2 (by decide)
    have hp2 : 2 ^ (1 + (E i).card) = 2 * 2 ^ (E i).card := by
      rw [add_comm, pow_succ]; ring
    omega
  have hk_lt_2k : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k
  have hMiss_comp : 3 * (Miss.card * 2 ^ (k - 2)) ≤ Miss.card * 2 ^ k := by
    calc
      3 * (Miss.card * 2 ^ (k - 2)) ≤ 4 * (Miss.card * 2 ^ (k - 2)) := by omega
      _ = Miss.card * (4 * 2 ^ (k - 2)) := by ring
      _ = Miss.card * 2 ^ k := by rw [← h2k_4]
  have hcombine : ∀ (nz nz0 nz1 nz2 p2k a1 a2 m3 m4 rhs : ℕ),
      nz0 + nz1 + nz2 ≤ nz →
      p2k + a1 ≤ nz0 + k + m3 →
      a2 ≤ nz1 →
      m4 ≤ nz2 →
      a1 + a2 = rhs →
      k + 1 ≤ p2k →
      m3 ≤ m4 →
      1 + (p2k - k - 1 + rhs) ≤ nz := by
    intros; omega
  exact hcombine NZ.card NZ0.card NZ1.card NZ2.card (2 ^ k)
    (k * 2 ^ (k - 1)) (2 ^ k * ∑ i : Fin k, b i)
    (3 * (Miss.card * 2 ^ (k - 2))) (Miss.card * 2 ^ k)
    (2 ^ (k - 1) * ∑ i : Fin k, (2 ^ (1 + (E i).card) - 1))
    hNZ_split hNZ0_lb hNZ1_lb hNZ2_lb hleaf_ident hk_lt_2k hMiss_comp

end Case2AllTwoLeaves

section UnifiedConnectedLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Master Lower Bound for Arbitrary Connected Finite Simple Graphs (`|V| = n ≥ 1`):**
Every connected `G : SimpleGraph V` on `n = Fintype.card V ≥ 1` vertices satisfies
`1 + cliqueLeavesVal k' l' ≤ (univ.filter (fun S => altSum G S ≠ 0)).card`
for some `1 ≤ k' ≤ n` and `l' : Fin k' → ℕ` with `∑ i, l' i = n - k'`. -/
theorem exists_clique_leaves_le_nonzero_altSum [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    let n := Fintype.card V
    ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ n ∧ ∃ l' : Fin k' → ℕ,
      (∑ i, l' i) = n - k' ∧
      1 + cliqueLeavesVal k' l' ≤
        (Finset.univ.filter (fun S : Finset V => altSum G S ≠ 0)).card := by
  classical
  intro n
  have hn_pos : 1 ≤ n := Fintype.card_pos
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · -- n = 1: k' = 1, l' = fun _ => 0 gives 1 + 0 = 1 ≤ NZ.card (since altSum G ∅ = 1 ≠ 0!)
    refine ⟨1, le_rfl, by omega, fun _ => 0, by simp; omega, ?_⟩
    unfold cliqueLeavesVal
    simp only [pow_one, Nat.sub_self, pow_zero, Finset.sum_const_zero, mul_zero, add_zero]
    refine Finset.card_pos.2 ⟨∅, ?_⟩
    simp
  · -- n ≥ 2: apply Bollobás–Cockayne to extract minimum dominating set D with private neighbors!
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨D, hD_dom, _, hD_priv⟩ := bollobas_cockayne_exists G hconn
    set k := D.card
    have hk_pos : 1 ≤ k := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      rcases hD_dom v₀ with hv | ⟨x, hx, _⟩
      · exact Finset.card_pos.2 ⟨v₀, hv⟩
      · exact Finset.card_pos.2 ⟨x, hx⟩
    rcases eq_or_lt_of_le hk_pos with hk1 | hk2
    · -- k = 1: D = {x₀} is a 1-vertex dominating set => {x₀} is a maximal independent set of G!
      obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.1 hk1.symm
      have hind_x₀ : G.IsIndepSet (({x₀} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact (hab (ha.trans hb.symm)).elim
      have hmax_x₀ : ∀ v : V, v ∉ ({x₀} : Finset V) → ∃ u ∈ ({x₀} : Finset V), G.Adj u v := by
        intro v hv
        rcases hD_dom v with hv_in | ⟨u, hu, hadj⟩
        · exact (hv hv_in).elim
        · exact ⟨u, hu, hadj⟩
      have hmis := mis_projection_card_le G {x₀} hind_x₀ hmax_x₀
      have hcard_compl : (Finset.univ \ ({x₀} : Finset V)).card = n - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
      rw [hcard_compl] at hmis
      refine ⟨1, le_rfl, by omega, fun _ => n - 1, by simp, ?_⟩
      unfold cliqueLeavesVal
      simp only [pow_one, Nat.sub_self, pow_zero, one_mul, Finset.univ_unique,
        Finset.sum_singleton, zero_add]
      have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    · -- k ≥ 2: enumerate D via eD : Fin k ≃ D, choose private neighbors y i, and assign extra vertices!
      let eD : Fin k ≃ {v : V // v ∈ D} := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let x : Fin k → V := fun i => (eD i).val
      have hx_inj : Function.Injective x := fun i j h => eD.injective (Subtype.ext h)
      have hx_im : Finset.univ.image x = D := by
        ext v
        simp only [x, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (eD i).property
        · intro hvD; exact ⟨eD.symm ⟨v, hvD⟩, by simp⟩
      have hex_y : ∀ i : Fin k, ∃ y : V, y ∉ D ∧ G.Adj (x i) y ∧
          ∀ x' ∈ D, x' ≠ x i → ¬ G.Adj x' y := fun i => hD_priv (x i) (eD i).property
      choose y hy_notD hxy_adj hy_priv_D using hex_y
      have hy_priv : ∀ i j : Fin k, j ≠ i → ¬ G.Adj (x j) (y i) := fun i j hji =>
        hy_priv_D i (x j) (eD j).property (fun hEq => hji (hx_inj hEq))
      have hy_inj : Function.Injective y := by
        intro i j hEq
        by_contra hne
        exact hy_priv j i hne (hEq ▸ hxy_adj i)
      set Y := (Finset.univ : Finset (Fin k)).image y
      -- Assign every vertex w ∈ Rem := univ \ (D ∪ Y) to an adjacent center idx w : Fin k
      set Rem := Finset.univ \ (D ∪ Y)
      have hex_center : ∀ w ∈ Rem, ∃ i : Fin k, G.Adj (x i) w := by
        intro w hw
        have hw_notD : w ∉ D := fun h => (Finset.mem_sdiff.1 hw).2 (Finset.mem_union_left Y h)
        rcases hD_dom w with h_in | ⟨z, hzD, hadj⟩
        · exact (hw_notD h_in).elim
        · exact ⟨eD.symm ⟨z, hzD⟩, by simpa [x] using hadj⟩
      let assign : (w : V) → w ∈ Rem → Fin k := fun w hw => (hex_center w hw).choose
      let E : Fin k → Finset V := fun i =>
        Rem.attach.filter (fun w => assign w.1 w.2 = i) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hE_disj : ∀ i j : Fin k, i ≠ j → Disjoint (E i) (E j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro w hwi hwj
        rcases Finset.mem_map.1 hwi with ⟨⟨w₁, hw₁⟩, h₁, rfl⟩
        rcases Finset.mem_map.1 hwj with ⟨⟨w₂, hw₂⟩, h₂, hEq⟩
        dsimp at hEq
        have hsub_eq : (⟨w₁, hw₁⟩ : {z // z ∈ Rem}) = ⟨w₂, hw₂⟩ := Subtype.ext hEq.symm
        rw [← hsub_eq] at h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hij (h₁.2.symm.trans h₂.2)
      have hE_notDY : ∀ i : Fin k, Disjoint (E i) (Finset.univ.image x ∪ Finset.univ.image y) := by
        rw [hx_im]
        intro i
        rw [Finset.disjoint_left]
        intro w hwi hwDY
        rcases Finset.mem_map.1 hwi with ⟨⟨w₁, hw₁⟩, _, rfl⟩
        exact (Finset.mem_sdiff.1 hw₁).2 hwDY
      have hE_adj : ∀ i : Fin k, ∀ w ∈ E i, G.Adj (x i) w := by
        intro i w hwi
        rcases Finset.mem_map.1 hwi with ⟨⟨w₁, hw₁⟩, hfilt, rfl⟩
        simp only [Finset.mem_filter] at hfilt
        rw [← hfilt.2]
        exact (hex_center w₁ hw₁).choose_spec
      have hE_cov : ∀ w ∈ Rem, ∃ i : Fin k, w ∈ E i := by
        intro w hw
        refine ⟨assign w hw, Finset.mem_map.2 ⟨⟨w, hw⟩, ?_, rfl⟩⟩
        simp
      -- Form star blocks B i := insert (x i) (insert (y i) (E i))
      let B : Fin k → Finset V := fun i => insert (x i) (insert (y i) (E i))
      let l : Fin k → ℕ := fun i => 1 + (E i).card
      have hB_card : ∀ i : Fin k, (B i).card = 1 + l i := by
        intro i
        have hx_not_yE : x i ∉ insert (y i) (E i) := by
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun hxy => hy_notD i (hxy ▸ (eD i).property), fun hxE => ?_⟩
          exact Finset.disjoint_left.1 (hE_notDY i) hxE
            (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
        have hy_not_E : y i ∉ E i := fun hyE =>
          Finset.disjoint_left.1 (hE_notDY i) hyE
            (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i)))
        dsimp [B, l]
        rw [Finset.card_insert_of_notMem hx_not_yE, Finset.card_insert_of_notMem hy_not_E]
        omega
      have hB_disj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro v hvi hvj
        have hv_cases1 : v = x i ∨ v = y i ∨ v ∈ E i := by
          simpa [B] using hvi
        have hv_cases2 : v = x j ∨ v = y j ∨ v ∈ E j := by
          simpa [B] using hvj
        rcases hv_cases1 with rfl | rfl | hvEi <;> rcases hv_cases2 with h2 | h2 | hvEj
        · exact hij (hx_inj h2)
        · exact hy_notD j (h2 ▸ (eD i).property)
        · exact Finset.disjoint_left.1 (hE_notDY j) hvEj
            (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
        · exact hy_notD i (h2.symm ▸ (eD j).property)
        · exact hij (hy_inj h2)
        · exact Finset.disjoint_left.1 (hE_notDY j) hvEj
            (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i)))
        · exact Finset.disjoint_left.1 (hE_notDY i) hvEi
            (Finset.mem_union_left _ (h2 ▸ Finset.mem_image_of_mem x (Finset.mem_univ j)))
        · exact Finset.disjoint_left.1 (hE_notDY i) hvEi
            (Finset.mem_union_right _ (h2 ▸ Finset.mem_image_of_mem y (Finset.mem_univ j)))
        · exact Finset.disjoint_left.1 (hE_disj i j hij) hvEi hvEj
      have hB_cov : ∀ v : V, ∃ i : Fin k, v ∈ B i := by
        intro v
        by_cases hvD : v ∈ D
        · rw [← hx_im] at hvD
          rcases Finset.mem_image.1 hvD with ⟨i, _, rfl⟩
          exact ⟨i, by simp [B]⟩
        · by_cases hvY : v ∈ Y
          · rcases Finset.mem_image.1 hvY with ⟨i, _, rfl⟩
            exact ⟨i, by simp [B]⟩
          · have hvRem : v ∈ Rem :=
              Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun h => (Finset.mem_union.1 h).elim hvD hvY⟩
            obtain ⟨i, hvi⟩ := hE_cov v hvRem
            exact ⟨i, by simp [B, hvi]⟩
      have hsum_B : k + ∑ i : Fin k, l i = n := by
        have huniv_eq : (Finset.univ : Finset (Fin k)).biUnion B = Finset.univ := by
          ext v; simp [hB_cov v]
        have hcard_u : ((Finset.univ : Finset (Fin k)).biUnion B).card = n := by
          rw [huniv_eq, Finset.card_univ]
        rw [Finset.card_biUnion (fun i _ j _ hij => hB_disj i j hij)] at hcard_u
        simp_rw [hB_card] at hcard_u
        rw [Finset.sum_add_distrib] at hcard_u
        simpa using hcard_u
      -- Branch between Case 1 (∃ i₀, l i₀ = 1) and Case 2 (∀ i, 2 ≤ l i)!
      by_cases hone : ∃ i₀ : Fin k, l i₀ = 1
      · -- Case 1: combine star_partition_card_le (T04) with case1_one_leaf_arithmetic_bound!
        have hl_pos : ∀ i : Fin k, 1 ≤ l i := fun i => by dsimp [l]; omega
        obtain ⟨k', hk'1, hk'n, l', hsum_l', harith⟩ :=
          case1_one_leaf_arithmetic_bound k n hk2 l hl_pos hone hsum_B
        have hstar := star_partition_card_le G hconn k hk2 B x hB_cov hB_disj
          (fun i => by simp [B])
          (fun i v hv hvx => by
            rcases Finset.mem_insert.1 hv with rfl | hv'
            · exact (hvx rfl).elim
            · rcases Finset.mem_insert.1 hv' with rfl | hvE
              · exact hxy_adj i
              · exact hE_adj i v hvE)
          (fun i => by rw [hB_card i]; dsimp [l]; omega)
        have hconv : (∑ i : Fin k, (2 ^ ((B i).card - 2) - 1)) =
            ∑ i : Fin k, (2 ^ (l i - 1) - 1) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hB_card i]
          have : 1 + l i - 2 = l i - 1 := by omega
          rw [this]
        rw [hconv] at hstar
        exact ⟨k', hk'1, hk'n, l', hsum_l', le_trans harith hstar⟩
      · -- Case 2: ∀ i, 2 ≤ l i => ∀ i, (E i).Nonempty, apply case2_all_two_leaves_bound directly!
        push_neg at hone
        have hE_ne : ∀ i : Fin k, (E i).Nonempty := by
          intro i
          have hne1 : l i ≠ 1 := hone i
          have hposE : 1 ≤ (E i).card := by dsimp [l] at hne1; omega
          exact Finset.card_pos.1 (by omega)
        have hcase2 := case2_all_two_leaves_bound G k hk2 x y hx_inj
          (by rw [hx_im]; exact hy_notD) hxy_adj hy_priv E hE_disj hE_notDY hE_adj hE_ne
        have hk_le_n : k ≤ n := by
          have : ∑ i : Fin k, l i ≥ k := by
            calc
              k = ∑ _i : Fin k, 1 := by simp
              _ ≤ ∑ i : Fin k, l i := Finset.sum_le_sum (fun i _ => by dsimp [l]; omega)
          omega
        exact ⟨k, by omega, hk_le_n, l, by omega, hcase2⟩

end UnifiedConnectedLowerBound

end FormalOeisA402716
