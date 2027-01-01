/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Signed multilinear-projection engine and connected star-partition lower bound for `OeisA402716`:
  1. `altSum G S` and `coeff G S = (-1)^|S| * altSum G S` recurrence & Fubini cancellation
     (zero polynomial-ring imports needed);
  2. Maximal-Independent-Set projection (`sum_coeff_mis_projection` and `T02`);
  3. Block inclusion-exclusion (`sum_coeff_full_blocks`), Matched-Pair Cross-Edge Bonus
     (`three_full_supports_of_matched_pairs_cross_edge`), and Overlap-Free Local Star-Block Bound;
  4. Connected graph independent-set upper bound `i(Q) ≤ 2^(|V| - 1) + 1` via farthest-vertex
     deletion (`Walk.takeUntil`), yielding Global Star-Partition Bound (`T04`).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace FormalOeisA402716

open scoped Classical

lemma neg_one_pow_eq_or (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl rfl

section CoeffEngine

variable {V : Type*} [DecidableEq V]

/-- Independence polynomial evaluated at `-1` on induced subgraph `G[S]`:
`∑_{I ⊆ S, Indep I} (-1)^|I|`. -/
noncomputable def altSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℤ :=
  ∑ I ∈ S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), (-1 : ℤ) ^ I.card

/-- Multilinear coefficient of `∏_{v ∈ S} x_v` in `∏_{uv ∈ E(G)} (1 - x_u x_v) mod (x_i^2 - x_i)`:
`(-1)^|S| * altSum G S`. -/
noncomputable def coeff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℤ :=
  (-1 : ℤ) ^ S.card * altSum G S

lemma coeff_ne_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    coeff G S ≠ 0 ↔ altSum G S ≠ 0 := by
  unfold coeff
  have hunit : (-1 : ℤ) ^ S.card ≠ 0 := pow_ne_zero _ (by decide)
  exact mul_ne_zero_iff.trans ⟨fun h => h.2, fun h => ⟨hunit, h⟩⟩

@[simp]
lemma altSum_empty (G : SimpleGraph V) [DecidableRel G.Adj] : altSum G ∅ = 1 := by
  unfold altSum
  have h : (∅ : Finset V).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    refine ⟨fun h => h.1, ?_⟩
    rintro rfl
    refine ⟨rfl, ?_⟩
    intro a ha; simp at ha
  rw [h, Finset.sum_singleton, Finset.card_empty, pow_zero]

@[simp]
lemma coeff_empty (G : SimpleGraph V) [DecidableRel G.Adj] : coeff G ∅ = 1 := by
  simp [coeff]

/-- Elementary alternating sum over `M.powerset`: `1` if `M = ∅`, else `0`. -/
lemma sum_powerset_neg_one_pow (M : Finset V) :
    (∑ U ∈ M.powerset, (-1 : ℤ) ^ U.card) = if M = ∅ then 1 else 0 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert x N hx _ =>
    have hne : insert x N ≠ ∅ := Finset.insert_ne_empty x N
    rw [if_neg hne, Finset.powerset_insert, Finset.sum_union]
    · have himg :
          (∑ U ∈ N.powerset.image (insert x), (-1 : ℤ) ^ U.card) =
            - (∑ U ∈ N.powerset, (-1 : ℤ) ^ U.card) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun U hU => ?_)
          have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.1 hU h)
          rw [Finset.card_insert_of_notMem hxU, pow_succ]
          ring
        · intro U₁ hU₁ U₂ hU₂ hEq
          have hx₁ : x ∉ U₁ := fun h => hx (Finset.mem_powerset.1 hU₁ h)
          have hx₂ : x ∉ U₂ := fun h => hx (Finset.mem_powerset.1 hU₂ h)
          have := congrArg (fun S => S.erase x) hEq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      rcases Finset.mem_image.1 hU₂ with ⟨W, _, rfl⟩
      exact hx (Finset.mem_powerset.1 hU₁ (Finset.mem_insert_self x W))

/-- Deletion-neighborhood recurrence for `altSum G S` at any vertex `v ∈ S`. -/
lemma altSum_erase_sub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {v : V} (hv : v ∈ S) :
    altSum G S =
      altSum G (S.erase v) - altSum G ((S.erase v).filter (fun u => ¬ G.Adj v u)) := by
  unfold altSum
  set F := S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
  have hsplit :
      (∑ I ∈ F, (-1 : ℤ) ^ I.card) =
        (∑ I ∈ F.filter (fun I => v ∉ I), (-1 : ℤ) ^ I.card) +
          (∑ I ∈ F.filter (fun I => v ∈ I), (-1 : ℤ) ^ I.card) := by
    have := (Finset.sum_filter_add_sum_filter_not F (fun I : Finset V => v ∈ I)
      (fun I => (-1 : ℤ) ^ I.card)).symm
    omega
  rw [hsplit]
  have hno :
      F.filter (fun I => v ∉ I) =
        (S.erase v).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)) := by
    ext I
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hIS, hind⟩, hvI⟩
      refine ⟨fun u hu => Finset.mem_erase.2 ⟨fun huv => hvI (huv ▸ hu), hIS hu⟩, hind⟩
    · rintro ⟨hIE, hind⟩
      refine ⟨⟨fun u hu => Finset.mem_of_mem_erase (hIE hu), hind⟩,
        fun hvI => (Finset.mem_erase.1 (hIE hvI)).1 rfl⟩
  rw [hno]
  set N' := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hyes :
      (∑ I ∈ F.filter (fun I => v ∈ I), (-1 : ℤ) ^ I.card) =
        - ∑ J ∈ N'.powerset.filter (fun J : Finset V => G.IsIndepSet (J : Set V)), (-1 : ℤ) ^ J.card := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun I _ => I.erase v) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hI
      rcases hI with ⟨⟨hIS, hind⟩, hvI⟩
      simp only [N', Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun u hu => ?_, hind.mono (by intro u hu; exact Finset.mem_of_mem_erase hu)⟩
      have huv : u ≠ v := (Finset.mem_erase.1 hu).1
      have huI : u ∈ I := Finset.mem_of_mem_erase hu
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨huv, hIS huI⟩, fun hadj => hind hvI huI huv.symm hadj⟩
    · intro I₁ hI₁ I₂ hI₂ hEq
      simp only [F, Finset.mem_filter] at hI₁ hI₂
      rw [← Finset.insert_erase hI₁.2, ← Finset.insert_erase hI₂.2, hEq]
    · intro J hJ
      simp only [N', Finset.mem_filter, Finset.mem_powerset] at hJ
      rcases hJ with ⟨hJN, hindJ⟩
      have hvJ : v ∉ J := fun hvJ => (Finset.mem_erase.1 (Finset.mem_filter.1 (hJN hvJ)).1).1 rfl
      refine ⟨insert v J, ?_, Finset.erase_insert hvJ⟩
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v J⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | huJ
        · exact hv
        · exact Finset.mem_of_mem_erase (Finset.mem_filter.1 (hJN huJ)).1
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haJ
        · rcases hb with rfl | hbJ
          · exact (hab rfl).elim
          · exact (Finset.mem_filter.1 (hJN hbJ)).2
        · rcases hb with rfl | hbJ
          · exact fun hadj => (Finset.mem_filter.1 (hJN haJ)).2 hadj.symm
          · exact hindJ haJ hbJ hab
    · intro I hI
      simp only [F, Finset.mem_filter] at hI
      have hcard : I.card = (I.erase v).card + 1 := by
        have hpos : 1 ≤ I.card := Finset.card_pos.2 ⟨v, hI.2⟩
        rw [Finset.card_erase_of_mem hI.2]
        omega
      rw [hcard, pow_succ]
      ring
  rw [hyes]
  ring

/-- Master Fubini cancellation identity:
for disjoint `R, A : Finset V`, summing `coeff G (R ∪ T)` over `T ⊆ A` cancels every
independent set `I ⊆ R ∪ A` that fails to contain all of `A`. -/
lemma sum_coeff_superset (G : SimpleGraph V) [DecidableRel G.Adj]
    (R A : Finset V) (hdisj : Disjoint R A) :
    (∑ T ∈ A.powerset, coeff G (R ∪ T)) =
      (-1 : ℤ) ^ (R.card + A.card) *
        ∑ I ∈ (R ∪ A).powerset.filter (fun I => A ⊆ I ∧ G.IsIndepSet (I : Set V)),
          (-1 : ℤ) ^ I.card := by
  unfold coeff altSum
  have hterm : ∀ T ∈ A.powerset,
      (-1 : ℤ) ^ (R ∪ T).card *
          (∑ I ∈ (R ∪ T).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), (-1 : ℤ) ^ I.card) =
        ∑ I ∈ (R ∪ A).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          if I \ R ⊆ T then (-1 : ℤ) ^ R.card * (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ I.card else 0 := by
    intro T hT
    have hTA : T ⊆ A := Finset.mem_powerset.1 hT
    have hdisjRT : Disjoint R T := hdisj.mono_right hTA
    have hcardRT : (R ∪ T).card = R.card + T.card := Finset.card_union_of_disjoint hdisjRT
    rw [hcardRT, pow_add, Finset.mul_sum, ← Finset.sum_filter]
    have hset :
        ((R ∪ A).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))).filter
            (fun I => I \ R ⊆ T) =
          (R ∪ T).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V)) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hIRA, hind⟩, hsub⟩
        refine ⟨fun x hx => ?_, hind⟩
        by_cases hxR : x ∈ R
        · exact Finset.mem_union_left T hxR
        · exact Finset.mem_union_right R (hsub (Finset.mem_sdiff.2 ⟨hx, hxR⟩))
      · rintro ⟨hIRT, hind⟩
        refine ⟨⟨fun x hx => ?_, hind⟩, fun x hx => ?_⟩
        · rcases Finset.mem_union.1 (hIRT hx) with hxR | hxT
          · exact Finset.mem_union_left A hxR
          · exact Finset.mem_union_right R (hTA hxT)
        · rcases Finset.mem_sdiff.1 hx with ⟨hxI, hxR⟩
          rcases Finset.mem_union.1 (hIRT hxI) with h1 | h2
          · exact (hxR h1).elim
          · exact h2
    rw [hset]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  set AllInd := (R ∪ A).powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
  have hinner : ∀ I ∈ AllInd,
      (∑ T ∈ A.powerset,
          if I \ R ⊆ T then (-1 : ℤ) ^ R.card * (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ I.card else 0) =
        if A ⊆ I then (-1 : ℤ) ^ (R.card + A.card) * (-1 : ℤ) ^ I.card else 0 := by
    intro I hI
    simp only [AllInd, Finset.mem_filter, Finset.mem_powerset] at hI
    have hK_sub : I \ R ⊆ A := by
      intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxI, hxR⟩
      rcases Finset.mem_union.1 (hI.1 hxI) with h1 | h2
      · exact (hxR h1).elim
      · exact h2
    set K := I \ R
    rw [← Finset.sum_filter]
    have hbij :
        (∑ T ∈ A.powerset.filter (fun T => K ⊆ T),
            (-1 : ℤ) ^ R.card * (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ I.card) =
          (-1 : ℤ) ^ R.card * (-1 : ℤ) ^ K.card * (-1 : ℤ) ^ I.card *
            ∑ U ∈ (A \ K).powerset, (-1 : ℤ) ^ U.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => T \ K) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl _)
      · intro T₁ hT₁ T₂ hT₂ hEq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        rw [← Finset.union_sdiff_of_subset hT₁.2, ← Finset.union_sdiff_of_subset hT₂.2, hEq]
      · intro U hU
        have hUA : U ⊆ A \ K := Finset.mem_powerset.1 hU
        refine ⟨K ∪ U, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hK_sub (hUA.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩
        · have hdKU : Disjoint K U := disjoint_sdiff_self_right.mono_right hUA
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxK | hxU, hnotK⟩
            · exact (hnotK hxK).elim
            · exact hxU
          · intro hxU
            exact ⟨Or.inr hxU, fun hxK => Finset.disjoint_left.1 hdKU hxK hxU⟩
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        have hcardT : T.card = K.card + (T \ K).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hT.2]
        rw [hcardT, pow_add]
        ring
    rw [hbij, sum_powerset_neg_one_pow]
    have hAK_iff : A \ K = ∅ ↔ A ⊆ I := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro hsub x hxA
        exact (Finset.mem_sdiff.1 (hsub hxA)).1
      · intro hsub x hxA
        exact Finset.mem_sdiff.2 ⟨hsub hxA, fun hxR => Finset.disjoint_left.1 hdisj hxR hxA⟩
    by_cases hAI : A ⊆ I
    · have hAK : A \ K = ∅ := hAK_iff.2 hAI
      have hKA : K = A := Finset.Subset.antisymm hK_sub (Finset.sdiff_eq_empty_iff_subset.1 hAK)
      rw [if_pos hAK, if_pos hAI, hKA, pow_add]
      ring
    · have hAK : A \ K ≠ ∅ := fun h => hAI (hAK_iff.1 h)
      rw [if_neg hAK, if_neg hAI]
      ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.mul_sum]
  congr 1
  ext I
  simp only [AllInd, Finset.mem_filter]
  tauto

/-- Sum of `coeff G S` over all subsets `S ⊆ U`: `1` if `U` is independent, else `0`. -/
lemma sum_coeff_powerset_eq (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (∑ S ∈ U.powerset, coeff G S) = if G.IsIndepSet (U : Set V) then 1 else 0 := by
  have h := sum_coeff_superset G ∅ U (Finset.disjoint_empty_left U)
  simp only [Finset.empty_union, Finset.card_empty, zero_add] at h
  rw [h]
  by_cases hind : G.IsIndepSet (U : Set V)
  · have hfilt :
        U.powerset.filter (fun I => U ⊆ I ∧ G.IsIndepSet (I : Set V)) = {U} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hIU, hUI, _⟩; exact Finset.Subset.antisymm hIU hUI
      · rintro rfl; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, hind⟩
    rw [hfilt, if_pos hind, Finset.sum_singleton, ← pow_add]
    have heven : Even (U.card + U.card) := Even.add_self U.card
    exact heven.neg_one_pow
  · have hfilt :
        U.powerset.filter (fun I => U ⊆ I ∧ G.IsIndepSet (I : Set V)) = ∅ := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
      intro hIU hUI hI
      have hEq : I = U := Finset.Subset.antisymm hIU hUI
      exact hind (hEq ▸ hI)
    rw [hfilt, if_neg hind, Finset.sum_empty, mul_zero]

/-- **Maximal-Independent-Set Projection Identity:**
If `A ⊆ U` is a maximal independent set of `G[U]` and `R ⊆ U \ A`, then
`∑_{T ⊆ A} coeff G (R ∪ T) = (-1)^|R|`. -/
lemma sum_coeff_mis_projection (G : SimpleGraph V) [DecidableRel G.Adj]
    (U A R : Finset V) (hAU : A ⊆ U) (hRU : R ⊆ U \ A)
    (hind : G.IsIndepSet (A : Set V))
    (hmax : ∀ v ∈ U \ A, ∃ u ∈ A, G.Adj u v) :
    (∑ T ∈ A.powerset, coeff G (R ∪ T)) = (-1 : ℤ) ^ R.card := by
  have hdisj : Disjoint R A := disjoint_sdiff_self_left.mono_left hRU
  rw [sum_coeff_superset G R A hdisj]
  have hfilt :
      (R ∪ A).powerset.filter (fun I => A ⊆ I ∧ G.IsIndepSet (I : Set V)) = {A} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hIRA, hAI, hindI⟩
      refine Finset.Subset.antisymm (fun v hvI => ?_) hAI
      rcases Finset.mem_union.1 (hIRA hvI) with hvR | hvA
      · obtain ⟨u, huA, hadj⟩ := hmax v (hRU hvR)
        have huv : u ≠ v := G.ne_of_adj hadj
        exact (hindI (hAI huA) hvI huv hadj).elim
      · exact hvA
    · rintro rfl
      exact ⟨Finset.subset_union_right, Finset.Subset.refl _, hind⟩
  rw [hfilt, Finset.sum_singleton, pow_add, mul_assoc, ← pow_add]
  have heven : Even (A.card + A.card) := Even.add_self A.card
  rw [heven.neg_one_pow, mul_one]

/-- Every independent subset `I₀ ⊆ U` extends to a maximal independent set `A ⊆ U` of `G[U]`. -/
lemma exists_mis_superset (G : SimpleGraph V) [DecidableRel G.Adj]
    (U I₀ : Finset V) (hI₀ : I₀ ⊆ U) (hind₀ : G.IsIndepSet (I₀ : Set V)) :
    ∃ A : Finset V, I₀ ⊆ A ∧ A ⊆ U ∧ G.IsIndepSet (A : Set V) ∧
      ∀ v ∈ U \ A, ∃ u ∈ A, G.Adj u v := by
  set Cand : Finset (Finset V) := U.powerset.filter (fun A => I₀ ⊆ A ∧ G.IsIndepSet (A : Set V))
  have hne : Cand.Nonempty := ⟨I₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI₀, Finset.Subset.refl _, hind₀⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Cand Finset.card hne
  simp only [Cand, Finset.mem_filter, Finset.mem_powerset] at hA_mem
  rcases hA_mem with ⟨hAU, hI₀A, hindA⟩
  refine ⟨A, hI₀A, hAU, hindA, ?_⟩
  intro v hv
  rcases Finset.mem_sdiff.1 hv with ⟨hvU, hvA⟩
  by_contra hno
  push_neg at hno
  have hind_ins : G.IsIndepSet ((insert v A : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | haA
    · rcases hb with rfl | hbA
      · exact (hab rfl).elim
      · exact fun hadj => hno b hbA hadj.symm
    · rcases hb with rfl | hbA
      · exact hno a haA
      · exact hindA haA hbA hab
  have hins_mem : insert v A ∈ Cand := by
    simp only [Cand, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset_iff.2 ⟨hvU, hAU⟩,
      hI₀A.trans (Finset.subset_insert v A), hind_ins⟩
  have hle := hA_max (insert v A) hins_mem
  rw [Finset.card_insert_of_notMem hvA] at hle
  omega

/-- Block inclusion-exclusion identity: if `B i` (`i ∈ J`) are pairwise disjoint and none is
independent in `G`, then `∑_{S ⊆ ⋃_{i∈J} B_i, ∀ i∈J, S ∩ B_i ≠ ∅} coeff G S = (-1)^|J|`. -/
lemma sum_coeff_full_blocks {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset ι) (B : ι → Finset V)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (hnot_ind : ∀ i ∈ J, ¬ G.IsIndepSet (B i : Set V)) :
    (∑ S ∈ (J.biUnion B).powerset.filter (fun S => ∀ i ∈ J, (S ∩ B i).Nonempty), coeff G S) =
      (-1 : ℤ) ^ J.card := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | ind m ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · simp at hn; subst hn; simp
    · have hU_not_ind : ¬ G.IsIndepSet ((J.biUnion B : Finset V) : Set V) := by
        obtain ⟨i, hiJ⟩ := hJne
        intro hindU
        exact hnot_ind i hiJ (hindU.mono (by
          intro x hx
          exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hiJ, hx⟩)))
      have htot : ∑ S ∈ (J.biUnion B).powerset, coeff G S = 0 := by
        rw [sum_coeff_powerset_eq, if_neg hU_not_ind]
      let occ : Finset V → Finset ι := fun S => J.filter (fun i => (S ∩ B i).Nonempty)
      have hpart :
          (∑ S ∈ (J.biUnion B).powerset, coeff G S) =
            ∑ K ∈ J.powerset,
              ∑ S ∈ (J.biUnion B).powerset.filter (fun S => occ S = K), coeff G S := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext S
          simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
          constructor
          · intro hS
            exact ⟨occ S, Finset.filter_subset _ J, hS, rfl⟩
          · rintro ⟨K, _, hS, _⟩
            exact hS
        · intro K₁ _ K₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro S h₁ h₂
          simp only [Finset.mem_filter] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2)
      have hslice : ∀ K ∈ J.powerset,
          (J.biUnion B).powerset.filter (fun S => occ S = K) =
            (K.biUnion B).powerset.filter (fun S => ∀ i ∈ K, (S ∩ B i).Nonempty) := by
        intro K hK
        have hKJ : K ⊆ J := Finset.mem_powerset.1 hK
        ext S
        simp only [occ, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hSJ, hEq⟩
          refine ⟨fun x hxS => ?_, fun i hiK => ?_⟩
          · obtain ⟨i, hiJ, hxi⟩ := Finset.mem_biUnion.1 (hSJ hxS)
            have hiK : i ∈ K := by
              rw [← hEq]
              exact Finset.mem_filter.2 ⟨hiJ, ⟨x, Finset.mem_inter.2 ⟨hxS, hxi⟩⟩⟩
            exact Finset.mem_biUnion.2 ⟨i, hiK, hxi⟩
          · rw [← hEq] at hiK
            exact (Finset.mem_filter.1 hiK).2
        · rintro ⟨hSK, hfull⟩
          refine ⟨hSK.trans (Finset.biUnion_mono (fun i _ => Finset.Subset.refl (B i)) |>.trans ?_), ?_⟩
          · intro x hx
            obtain ⟨i, hiK, hxi⟩ := Finset.mem_biUnion.1 hx
            exact Finset.mem_biUnion.2 ⟨i, hKJ hiK, hxi⟩
          · ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiJ, x, hx⟩
              rcases Finset.mem_inter.1 hx with ⟨hxS, hxi⟩
              obtain ⟨j, hjK, hxj⟩ := Finset.mem_biUnion.1 (hSK hxS)
              by_cases hij : i = j
              · exact hij ▸ hjK
              · exact (Finset.disjoint_left.1 (hdisj i hiJ j (hKJ hjK) hij) hxi hxj).elim
            · intro hiK
              exact ⟨hKJ hiK, hfull i hiK⟩
      rw [hpart] at htot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self J)] at htot
      rw [hslice J (Finset.mem_powerset_self J)] at htot
      have hrest :
          (∑ K ∈ J.powerset.erase J,
              ∑ S ∈ (J.biUnion B).powerset.filter (fun S => occ S = K), coeff G S) =
            ∑ K ∈ J.powerset.erase J, (-1 : ℤ) ^ K.card := by
        refine Finset.sum_congr rfl (fun K hK => ?_)
        rcases Finset.mem_erase.1 hK with ⟨hneK, hKJ⟩
        rw [hslice K hKJ]
        have hsub : K ⊆ J := Finset.mem_powerset.1 hKJ
        have hlt : K.card < m := by
          rw [← hn]
          exact Finset.card_lt_card (lt_of_le_of_ne hsub hneK)
        exact ih K.card hlt K
          (fun i hi j hj => hdisj i (hsub hi) j (hsub hj))
          (fun i hi => hnot_ind i (hsub hi)) rfl
      rw [hrest] at htot
      have hpow0 : ∑ K ∈ J.powerset, (-1 : ℤ) ^ K.card = 0 := by
        rw [sum_powerset_neg_one_pow, if_neg hJne.ne_empty]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self J)] at hpow0
      rw [← hn]
      linarith

end CoeffEngine

section MatchedPairsAndStarBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **T02 Helper (`mis_projection_lower_bound`):**
Every maximal independent set `A` of `G` yields at least `2 ^ |V \ A|` nonzero `altSum` supports. -/
theorem mis_projection_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hind : G.IsIndepSet (A : Set V))
    (hmax : ∀ v : V, v ∉ A → ∃ u ∈ A, G.Adj u v) :
    2 ^ (Finset.univ \ A).card ≤
      (Finset.univ.filter (fun S : Finset V => altSum G S ≠ 0)).card := by
  have hEach : ∀ R ∈ (Finset.univ \ A).powerset,
      ∃ T ∈ A.powerset, coeff G (R ∪ T) ≠ 0 := by
    intro R hR
    have hRU : R ⊆ Finset.univ \ A := Finset.mem_powerset.1 hR
    have hsum := sum_coeff_mis_projection G Finset.univ A R (Finset.subset_univ A) hRU hind
      (fun v hv => hmax v (Finset.mem_sdiff.1 hv).2)
    have hne : (-1 : ℤ) ^ R.card ≠ 0 := pow_ne_zero _ (by decide)
    rw [← hsum] at hne
    obtain ⟨T, hT, hneT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨T, hT, hneT⟩
  choose f hf_mem hf_nz using hEach
  have hcard_pow : ((Finset.univ \ A).powerset).card = 2 ^ (Finset.univ \ A).card :=
    Finset.card_powerset _
  rw [← hcard_pow]
  refine Finset.card_le_card_of_injOn (fun R => if h : R ∈ (Finset.univ \ A).powerset then R ∪ f R h else ∅) ?_ ?_
  · intro R hR
    simp only [Finset.mem_coe] at hR ⊢
    rw [dif_pos hR]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (coeff_ne_zero_iff G _).1 (hf_nz R hR)⟩
  · intro R₁ hR₁ R₂ hR₂ hEq
    simp only [Finset.mem_coe] at hR₁ hR₂
    dsimp only at hEq
    rw [dif_pos hR₁, dif_pos hR₂] at hEq
    have h₁ : (R₁ ∪ f R₁ hR₁) \ A = R₁ := by
      have hd₁ : Disjoint R₁ A := disjoint_sdiff_self_left.mono_left (Finset.mem_powerset.1 hR₁)
      have hf₁ : f R₁ hR₁ ⊆ A := Finset.mem_powerset.1 (hf_mem R₁ hR₁)
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxR | hxf, hnotA⟩
        · exact hxR
        · exact (hnotA (hf₁ hxf)).elim
      · intro hxR
        exact ⟨Or.inl hxR, fun hxA => Finset.disjoint_left.1 hd₁ hxR hxA⟩
    have h₂ : (R₂ ∪ f R₂ hR₂) \ A = R₂ := by
      have hd₂ : Disjoint R₂ A := disjoint_sdiff_self_left.mono_left (Finset.mem_powerset.1 hR₂)
      have hf₂ : f R₂ hR₂ ⊆ A := Finset.mem_powerset.1 (hf_mem R₂ hR₂)
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxR | hxf, hnotA⟩
        · exact hxR
        · exact (hnotA (hf₂ hxf)).elim
      · intro hxR
        exact ⟨Or.inl hxR, fun hxA => Finset.disjoint_left.1 hd₂ hxR hxA⟩
    rw [← h₁, ← h₂, hEq]

/-- **Astra's Matched-Pair Connectivity Bonus (Lemma 1):**
Given `J : Finset ι` and pairwise disjoint 2-element edges `P i = {u i, v i}` (`G.Adj (u i) (v i)`),
if there is at least one cross-edge `G.Adj a b` with `a ∈ P p`, `b ∈ P q` (`p, q ∈ J`, `p ≠ q`),
then at least `3` subsets `S ⊆ J.biUnion P` have `coeff G S ≠ 0` and meet every `P i` (`i ∈ J`). -/
lemma three_full_supports_of_matched_pairs_cross_edge {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset ι) (u v : ι → V)
    (hadj_pair : ∀ i ∈ J, G.Adj (u i) (v i))
    (hdisj_pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint ({u i, v i} : Finset V) ({u j, v j}))
    {p q : ι} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠ q)
    {a a' b b' : V}
    (hP_p : ({u p, v p} : Finset V) = {a, a'}) (hadj_p : G.Adj a a')
    (hP_q : ({u q, v q} : Finset V) = {b, b'}) (hadj_q : G.Adj b b')
    (hcross : G.Adj a b) :
    3 ≤ ((J.biUnion (fun i => ({u i, v i} : Finset V))).powerset.filter
      (fun S => (∀ i ∈ J, (S ∩ {u i, v i}).Nonempty) ∧ coeff G S ≠ 0)).card := by
  let P : ι → Finset V := fun i => {u i, v i}
  set U := J.biUnion P
  set FullAll := U.powerset.filter (fun S => ∀ i ∈ J, (S ∩ P i).Nonempty)
  have hbuild : ∀ (p₀ q₀ : ι) (hp₀ : p₀ ∈ J) (hq₀ : q₀ ∈ J) (hpq₀ : p₀ ≠ q₀)
      (x₀ x₀' y₀ y₀' : V),
      P p₀ = {x₀, x₀'} → G.Adj x₀ x₀' →
      P q₀ = {y₀, y₀'} → G.Adj y₀ y₀' → G.Adj x₀ y₀ →
      ∃ F ⊆ FullAll,
        (∀ S ∈ F, x₀' ∈ S ∧ y₀' ∉ S) ∧
        ((∑ S ∈ F, coeff G S) = 1 ∨ (∑ S ∈ F, coeff G S) = -1) := by
    intro p₀ q₀ hp₀ hq₀ hpq₀ x₀ x₀' y₀ y₀' hPp hAdjP hPq hAdjQ hCross₀
    have hx₀_U : x₀ ∈ U := Finset.mem_biUnion.2 ⟨p₀, hp₀, by rw [hPp]; simp⟩
    have hx₀'_U : x₀' ∈ U := Finset.mem_biUnion.2 ⟨p₀, hp₀, by rw [hPp]; simp⟩
    have hy₀_U : y₀ ∈ U := Finset.mem_biUnion.2 ⟨q₀, hq₀, by rw [hPq]; simp⟩
    have hx₀_ne_y₀' : x₀ ≠ y₀' := by
      intro hEq
      have h1 : x₀ ∈ P p₀ := by rw [hPp]; simp
      have h2 : x₀ ∈ P q₀ := by rw [hEq, hPq]; simp
      exact Finset.disjoint_left.1 (hdisj_pair p₀ hp₀ q₀ hq₀ hpq₀) h1 h2
    have hx₀'_ne_y₀' : x₀' ≠ y₀' := by
      intro hEq
      have h1 : x₀' ∈ P p₀ := by rw [hPp]; simp
      have h2 : x₀' ∈ P q₀ := by rw [hEq, hPq]; simp
      exact Finset.disjoint_left.1 (hdisj_pair p₀ hp₀ q₀ hq₀ hpq₀) h1 h2
    have hy₀_ne_y₀' : y₀ ≠ y₀' := G.ne_of_adj hAdjQ
    set U₁ := U.erase y₀'
    have hx₀_U₁ : x₀ ∈ U₁ := Finset.mem_erase.2 ⟨hx₀_ne_y₀', hx₀_U⟩
    have hind_x₀ : G.IsIndepSet (({x₀} : Finset V) : Set V) := by
      intro z₁ hz₁ z₂ hz₂ hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz₁ hz₂
      exact (hne (hz₁.trans hz₂.symm)).elim
    obtain ⟨A, hx₀A, hAU₁, hindA, hmaxA⟩ :=
      exists_mis_superset G U₁ {x₀} (Finset.singleton_subset_iff.2 hx₀_U₁) hind_x₀
    have hx₀_mem_A : x₀ ∈ A := hx₀A (Finset.mem_singleton_self x₀)
    set R := U₁ \ A
    have hproj := sum_coeff_mis_projection G U₁ A R hAU₁ (Finset.Subset.refl _) hindA hmaxA
    have hx₀'_R : x₀' ∈ R := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hx₀'_ne_y₀', hx₀'_U⟩, ?_⟩
      intro hx'A
      exact hindA hx₀_mem_A hx'A (G.ne_of_adj hAdjP) hAdjP
    have hy₀_R : y₀ ∈ R := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hy₀_ne_y₀', hy₀_U⟩, ?_⟩
      intro hyA
      exact hindA hx₀_mem_A hyA (G.ne_of_adj hCross₀) hCross₀
    set F := A.powerset.image (fun T => R ∪ T)
    have hinj : ∀ T₁ ∈ A.powerset, ∀ T₂ ∈ A.powerset, R ∪ T₁ = R ∪ T₂ → T₁ = T₂ := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have hd₁ : Disjoint R T₁ := disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.1 hT₁)
      have hd₂ : Disjoint R T₂ := disjoint_sdiff_self_left.mono_right (Finset.mem_powerset.1 hT₂)
      have := congrArg (fun S => S \ R) hEq
      simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using this
    refine ⟨F, ?_, ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.1 hS with ⟨T, hT, rfl⟩
      have hTA : T ⊆ A := Finset.mem_powerset.1 hT
      have hSU₁ : R ∪ T ⊆ U₁ := Finset.union_subset Finset.sdiff_subset (hTA.trans hAU₁)
      simp only [FullAll, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hSU₁.trans (Finset.erase_subset y₀' U), fun i hiJ => ?_⟩
      by_cases hip : i = p₀
      · subst hip
        exact ⟨x₀', Finset.mem_inter.2 ⟨Finset.mem_union_left T hx₀'_R, by rw [hPp]; simp⟩⟩
      · by_cases hiq : i = q₀
        · subst hiq
          exact ⟨y₀, Finset.mem_inter.2 ⟨Finset.mem_union_left T hy₀_R, by rw [hPq]; simp⟩⟩
        · have hui_ne : u i ≠ y₀' := by
            intro hEq
            have h1 : u i ∈ P i := by simp [P]
            have h2 : u i ∈ P q₀ := by rw [hEq, hPq]; simp
            exact Finset.disjoint_left.1 (hdisj_pair i hiJ q₀ hq₀ hiq) h1 h2
          have hvi_ne : v i ≠ y₀' := by
            intro hEq
            have h1 : v i ∈ P i := by simp [P]
            have h2 : v i ∈ P q₀ := by rw [hEq, hPq]; simp
            exact Finset.disjoint_left.1 (hdisj_pair i hiJ q₀ hq₀ hiq) h1 h2
          have hui_U₁ : u i ∈ U₁ :=
            Finset.mem_erase.2 ⟨hui_ne, Finset.mem_biUnion.2 ⟨i, hiJ, by simp [P]⟩⟩
          have hvi_U₁ : v i ∈ U₁ :=
            Finset.mem_erase.2 ⟨hvi_ne, Finset.mem_biUnion.2 ⟨i, hiJ, by simp [P]⟩⟩
          by_cases huiA : u i ∈ A
          · have hvi_notA : v i ∉ A := fun hviA =>
              hindA huiA hviA (G.ne_of_adj (hadj_pair i hiJ)) (hadj_pair i hiJ)
            exact ⟨v i, Finset.mem_inter.2
              ⟨Finset.mem_union_left T (Finset.mem_sdiff.2 ⟨hvi_U₁, hvi_notA⟩), by simp [P]⟩⟩
          · exact ⟨u i, Finset.mem_inter.2
              ⟨Finset.mem_union_left T (Finset.mem_sdiff.2 ⟨hui_U₁, huiA⟩), by simp [P]⟩⟩
    · intro S hS
      rcases Finset.mem_image.1 hS with ⟨T, hT, rfl⟩
      have hSU₁ : R ∪ T ⊆ U₁ :=
        Finset.union_subset Finset.sdiff_subset ((Finset.mem_powerset.1 hT).trans hAU₁)
      exact ⟨Finset.mem_union_left T hx₀'_R,
        fun hy' => (Finset.mem_erase.1 (hSU₁ hy')).1 rfl⟩
    · rw [Finset.sum_image (fun T₁ h₁ T₂ h₂ hEq => hinj T₁ h₁ T₂ h₂ hEq), hproj]
      exact neg_one_pow_eq_or R.card
  obtain ⟨F₁, hF₁_sub, hF₁_mem, hF₁_sum⟩ :=
    hbuild p q hp hq hpq a a' b b' hP_p hadj_p hP_q hadj_q hcross
  obtain ⟨F₂, hF₂_sub, hF₂_mem, hF₂_sum⟩ :=
    hbuild q p hq hp hpq.symm b b' a a' hP_q hadj_q hP_p hadj_p hcross.symm
  have hdisj12 : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    exact (hF₂_mem S hS₂).2 (hF₁_mem S hS₁).1
  have hnz₁ : ∃ S₁ ∈ F₁, coeff G S₁ ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rcases hF₁_sum with h | h <;> omega
  have hnz₂ : ∃ S₂ ∈ F₂, coeff G S₂ ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    rcases hF₂_sum with h | h <;> omega
  have htot_sum : (∑ S ∈ FullAll, coeff G S) = (-1 : ℤ) ^ J.card := by
    refine sum_coeff_full_blocks G J P hdisj_pair (fun i hiJ hindP => ?_)
    have hu_mem : u i ∈ (P i : Set V) := by simp [P]
    have hv_mem : v i ∈ (P i : Set V) := by simp [P]
    exact hindP hu_mem hv_mem (G.ne_of_adj (hadj_pair i hiJ)) (hadj_pair i hiJ)
  have htot_odd : (∑ S ∈ FullAll, coeff G S) = 1 ∨ (∑ S ∈ FullAll, coeff G S) = -1 := by
    rw [htot_sum]
    exact neg_one_pow_eq_or J.card
  set F₃ := FullAll \ (F₁ ∪ F₂)
  have hsplit_all :
      (∑ S ∈ FullAll, coeff G S) =
        (∑ S ∈ F₁, coeff G S) + (∑ S ∈ F₂, coeff G S) + (∑ S ∈ F₃, coeff G S) := by
    have hsub12 : F₁ ∪ F₂ ⊆ FullAll := Finset.union_subset hF₁_sub hF₂_sub
    have h1 := (Finset.sum_sdiff hsub12 (f := fun S => coeff G S)).symm
    rw [Finset.sum_union hdisj12] at h1
    linarith
  have hnz₃ : ∃ S₃ ∈ F₃, coeff G S₃ ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    intro h0
    rw [h0] at hsplit_all
    rcases htot_odd with ht | ht <;> rcases hF₁_sum with h1 | h1 <;> rcases hF₂_sum with h2 | h2 <;> linarith
  obtain ⟨S₁, hS₁, hc₁⟩ := hnz₁
  obtain ⟨S₂, hS₂, hc₂⟩ := hnz₂
  obtain ⟨S₃, hS₃, hc₃⟩ := hnz₃
  have hne12 : S₁ ≠ S₂ := fun hEq => Finset.disjoint_left.1 hdisj12 hS₁ (hEq ▸ hS₂)
  have hne13 : S₁ ≠ S₃ := fun hEq =>
    (Finset.mem_sdiff.1 (hEq ▸ hS₃)).2 (Finset.mem_union_left F₂ hS₁)
  have hne23 : S₂ ≠ S₃ := fun hEq =>
    (Finset.mem_sdiff.1 (hEq ▸ hS₃)).2 (Finset.mem_union_right F₁ hS₂)
  set Triple : Finset (Finset V) := {S₁, S₂, S₃}
  have hTriple_card : Triple.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
  rw [← hTriple_card]
  refine Finset.card_le_card (fun S hS => ?_)
  have hTarget :
      U.powerset.filter (fun S => (∀ i ∈ J, (S ∩ P i).Nonempty) ∧ coeff G S ≠ 0) =
        FullAll.filter (fun S => coeff G S ≠ 0) := by
    ext T; simp [FullAll, and_assoc]
  rw [hTarget]
  rcases Finset.mem_insert.1 hS with rfl | hS
  · exact Finset.mem_filter.2 ⟨hF₁_sub hS₁, hc₁⟩
  · rcases Finset.mem_insert.1 hS with rfl | hS
    · exact Finset.mem_filter.2 ⟨hF₂_sub hS₂, hc₂⟩
    · rw [Finset.mem_singleton.1 hS]
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hS₃).1, hc₃⟩

/-- **Astra's Overlap-Free Local Star-Block Bound:** -/
lemma card_full_star_blocks {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Fin k → Finset V) (x : Fin k → V)
    (hpart_disj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j))
    (hx_mem : ∀ i : Fin k, x i ∈ B i)
    (hx_star : ∀ i : Fin k, ∀ v ∈ B i, v ≠ x i → G.Adj (x i) v)
    (hl_pos : ∀ i : Fin k, 2 ≤ (B i).card)
    (J : Finset (Fin k)) (_hJne : J.Nonempty) :
    let b : Fin k → ℕ := fun i => 2 ^ ((B i).card - 2) - 1
    let FullJ := (J.biUnion B).powerset.filter
      (fun S => (∀ i ∈ J, (S ∩ B i).Nonempty) ∧ coeff G S ≠ 0)
    (1 + 2 * ∑ i ∈ J, b i ≤ FullJ.card) ∧
      ((∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ∃ u ∈ B p, ∃ w ∈ B q, G.Adj u w) →
        3 + 2 * ∑ i ∈ J, b i ≤ FullJ.card) := by
  dsimp only
  set b : Fin k → ℕ := fun i => 2 ^ ((B i).card - 2) - 1
  set FullJ := (J.biUnion B).powerset.filter
    (fun S => (∀ i ∈ J, (S ∩ B i).Nonempty) ∧ coeff G S ≠ 0)
  have hDecomp : ∀ (p_mate : Fin k → V)
      (_hp_mem : ∀ i : Fin k, p_mate i ∈ (B i).erase (x i)),
      ((J.biUnion (fun i => ({x i, p_mate i} : Finset V))).powerset.filter
        (fun S => (∀ i ∈ J, (S ∩ {x i, p_mate i}).Nonempty) ∧ coeff G S ≠ 0)).card +
        2 * ∑ i ∈ J, b i ≤ FullJ.card := by
    intro p_mate hp_mem
    let P : Fin k → Finset V := fun i => {x i, p_mate i}
    set FullPairs := (J.biUnion P).powerset.filter
      (fun S => (∀ i ∈ J, (S ∩ P i).Nonempty) ∧ coeff G S ≠ 0)
    let E' : Fin k → Finset V := fun i => ((B i).erase (x i)).erase (p_mate i)
    set Eall := J.biUnion E'
    have hP_sub : ∀ i : Fin k, P i ⊆ B i := by
      intro i z hz
      rcases Finset.mem_insert.1 hz with rfl | hzp
      · exact hx_mem i
      · rw [Finset.mem_singleton.1 hzp]
        exact Finset.mem_of_mem_erase (hp_mem i)
    have hP_adj : ∀ i : Fin k, G.Adj (x i) (p_mate i) := fun i =>
      hx_star i (p_mate i) (Finset.mem_of_mem_erase (hp_mem i)) (Finset.mem_erase.1 (hp_mem i)).1
    have hE'_card : ∀ i : Fin k, ((E' i).powerset.erase ∅).card = b i := by
      intro i
      have hc1 : ((B i).erase (x i)).card = (B i).card - 1 :=
        Finset.card_erase_of_mem (hx_mem i)
      have hc2 : (E' i).card = (B i).card - 2 := by
        dsimp [E']
        rw [Finset.card_erase_of_mem (hp_mem i), hc1]
        omega
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset, hc2]
    have hE'_disj_P : ∀ i ∈ J, ∀ j ∈ J, Disjoint (E' i) (P j) := by
      intro i _ j _
      by_cases hij : i = j
      · subst hij
        rw [Finset.disjoint_left]
        intro z hzE hzP
        rcases Finset.mem_insert.1 hzP with rfl | hzp
        · exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase hzE)).1 rfl
        · rw [Finset.mem_singleton.1 hzp] at hzE
          exact (Finset.mem_erase.1 hzE).1 rfl
      · exact (hpart_disj i j hij).mono
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (hP_sub j)
    have hEall_disj_JP : Disjoint Eall (J.biUnion P) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hE'_disj_P i hi j hj
    have hClassA : FullPairs ⊆ FullJ.filter (fun S => S ∩ Eall = ∅) := by
      intro S hS
      simp only [FullPairs, FullJ, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      rcases hS with ⟨hSP, hmeet, hnz⟩
      refine ⟨⟨hSP.trans (Finset.biUnion_mono (fun i _ => hP_sub i)), fun i hi => ?_, hnz⟩, ?_⟩
      · obtain ⟨z, hz⟩ := hmeet i hi
        exact ⟨z, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hz).1, hP_sub i (Finset.mem_inter.1 hz).2⟩⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hzS, hzE⟩
        exact Finset.disjoint_left.1 hEall_disj_JP hzE (hSP hzS)
    set Idx := (J.sigma (fun i => (E' i).powerset.erase ∅)) ×ˢ (Finset.univ : Finset Bool)
    have hIdx_card : Idx.card = 2 * ∑ i ∈ J, b i := by
      simp only [Idx, Finset.card_product, Finset.card_sigma, Finset.card_univ, Fintype.card_bool]
      rw [mul_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => hE'_card i)
    have hClassB : ∀ item ∈ Idx,
        ∃ S ∈ FullJ, S ∩ Eall = item.1.2 ∧ (p_mate item.1.1 ∈ S ↔ item.2 = true) := by
      intro item hitem
      rcases item with ⟨⟨i, W⟩, flag⟩
      simp only [Idx, Finset.mem_product, Finset.mem_sigma, Finset.mem_erase,
        Finset.mem_powerset, Finset.mem_univ, and_true] at hitem
      rcases hitem with ⟨hiJ, hW_ne, hWE'⟩
      have hW_nonempty : W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW_ne
      set U_W := (J.biUnion P) ∪ W
      have hx_UW : x i ∈ U_W :=
        Finset.mem_union_left W (Finset.mem_biUnion.2 ⟨i, hiJ, by simp [P]⟩)
      have hind_xi : G.IsIndepSet (({x i} : Finset V) : Set V) := by
        intro z₁ hz₁ z₂ hz₂ hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz₁ hz₂
        exact (hne (hz₁.trans hz₂.symm)).elim
      obtain ⟨A, hxiA, hAUW, hindA, hmaxA⟩ :=
        exists_mis_superset G U_W {x i} (Finset.singleton_subset_iff.2 hx_UW) hind_xi
      have hxi_mem_A : x i ∈ A := hxiA (Finset.mem_singleton_self (x i))
      set C := U_W \ A
      have hW_sub_C : W ⊆ C := by
        intro w hw
        have hwB : w ∈ B i := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hWE' hw))
        have hw_ne_x : w ≠ x i := (Finset.mem_erase.1 (Finset.mem_of_mem_erase (hWE' hw))).1
        refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hw, fun hwA => ?_⟩
        exact hindA hxi_mem_A hwA hw_ne_x.symm (hx_star i w hwB hw_ne_x)
      have hp_mem_C : p_mate i ∈ C := by
        refine Finset.mem_sdiff.2 ⟨Finset.mem_union_left W
          (Finset.mem_biUnion.2 ⟨i, hiJ, by simp [P]⟩), fun hpA => ?_⟩
        exact hindA hxi_mem_A hpA (G.ne_of_adj (hP_adj i)) (hP_adj i)
      let R : Finset V := if flag then C else C.erase (p_mate i)
      have hR_sub_C : R ⊆ C := by
        dsimp [R]; split_ifs
        · exact Finset.Subset.refl _
        · exact Finset.erase_subset _ _
      have hW_sub_R : W ⊆ R := by
        dsimp [R]; split_ifs
        · exact hW_sub_C
        · intro w hw
          refine Finset.mem_erase.2 ⟨?_, hW_sub_C hw⟩
          intro hwp
          exact (Finset.mem_erase.1 (hWE' (hwp ▸ hw))).1 rfl
      have hproj := sum_coeff_mis_projection G U_W A R hAUW hR_sub_C hindA hmaxA
      have hne_pow : (-1 : ℤ) ^ R.card ≠ 0 := pow_ne_zero _ (by decide)
      rw [← hproj] at hne_pow
      obtain ⟨T, hTA_pow, hnzT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_pow
      have hTA : T ⊆ A := Finset.mem_powerset.1 hTA_pow
      set S := R ∪ T
      have hS_sub_UW : S ⊆ U_W := Finset.union_subset (hR_sub_C.trans Finset.sdiff_subset) (hTA.trans hAUW)
      have hUW_sub_JB : U_W ⊆ J.biUnion B := by
        refine Finset.union_subset (Finset.biUnion_mono (fun j _ => hP_sub j)) ?_
        exact (hWE'.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans
          (Finset.subset_biUnion_of_mem B hiJ)
      refine ⟨S, ?_, ?_, ?_⟩
      · simp only [FullJ, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hS_sub_UW.trans hUW_sub_JB, fun j hjJ => ?_, hnzT⟩
        by_cases hji : j = i
        · subst hji
          obtain ⟨w, hwW⟩ := hW_nonempty
          exact ⟨w, Finset.mem_inter.2 ⟨Finset.mem_union_left T (hW_sub_R hwW),
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hWE' hwW))⟩⟩
        · have hxj_UW : x j ∈ U_W :=
            Finset.mem_union_left W (Finset.mem_biUnion.2 ⟨j, hjJ, by simp [P]⟩)
          have hpj_UW : p_mate j ∈ U_W :=
            Finset.mem_union_left W (Finset.mem_biUnion.2 ⟨j, hjJ, by simp [P]⟩)
          have hxj_ne_pi : x j ≠ p_mate i := fun hEq =>
            Finset.disjoint_left.1 (hpart_disj j i hji) (hx_mem j)
              (hEq ▸ Finset.mem_of_mem_erase (hp_mem i))
          have hpj_ne_pi : p_mate j ≠ p_mate i := fun hEq =>
            Finset.disjoint_left.1 (hpart_disj j i hji) (Finset.mem_of_mem_erase (hp_mem j))
              (hEq ▸ Finset.mem_of_mem_erase (hp_mem i))
          by_cases hxjA : x j ∈ A
          · have hpj_notA : p_mate j ∉ A := fun hpjA =>
              hindA hxjA hpjA (G.ne_of_adj (hP_adj j)) (hP_adj j)
            have hpj_R : p_mate j ∈ R := by
              dsimp [R]; split_ifs
              · exact Finset.mem_sdiff.2 ⟨hpj_UW, hpj_notA⟩
              · exact Finset.mem_erase.2 ⟨hpj_ne_pi, Finset.mem_sdiff.2 ⟨hpj_UW, hpj_notA⟩⟩
            exact ⟨p_mate j, Finset.mem_inter.2 ⟨Finset.mem_union_left T hpj_R,
              Finset.mem_of_mem_erase (hp_mem j)⟩⟩
          · have hxj_R : x j ∈ R := by
              dsimp [R]; split_ifs
              · exact Finset.mem_sdiff.2 ⟨hxj_UW, hxjA⟩
              · exact Finset.mem_erase.2 ⟨hxj_ne_pi, Finset.mem_sdiff.2 ⟨hxj_UW, hxjA⟩⟩
            exact ⟨x j, Finset.mem_inter.2 ⟨Finset.mem_union_left T hxj_R, hx_mem j⟩⟩
      · ext z
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hzS, hzEall⟩
          rcases Finset.mem_union.1 (hS_sub_UW hzS) with hzJP | hzW
          · exact (Finset.disjoint_left.1 hEall_disj_JP hzEall hzJP).elim
          · exact hzW
        · intro hzW
          exact ⟨Finset.mem_union_left T (hW_sub_R hzW),
            Finset.mem_biUnion.2 ⟨i, hiJ, hWE' hzW⟩⟩
      · have hp_notT : p_mate i ∉ T := fun hpT =>
          (Finset.mem_sdiff.1 hp_mem_C).2 (hTA hpT)
        cases flag
        · dsimp [R]
          simp only [Bool.false_eq_true, ite_false, iff_false]
          intro hpS
          rcases Finset.mem_union.1 hpS with hpR | hpT
          · exact (Finset.mem_erase.1 hpR).1 rfl
          · exact hp_notT hpT
        · dsimp [R]
          simp only [ite_true, iff_true]
          exact Finset.mem_union_left T hp_mem_C
    choose g hg_mem hg_inter hg_flag using hClassB
    have hB_le : Idx.card ≤ (FullJ.filter (fun S => S ∩ Eall ≠ ∅)).card := by
      refine Finset.card_le_card_of_injOn (fun item => if h : item ∈ Idx then g item h else ∅) ?_ ?_
      · intro item hitem
        simp only [Finset.mem_coe] at hitem ⊢
        rw [dif_pos hitem]
        have hneW : item.1.2 ≠ ∅ := by
          have hm := hitem
          simp only [Idx, Finset.mem_product, Finset.mem_sigma, Finset.mem_erase] at hm
          exact hm.1.2.1
        exact Finset.mem_filter.2 ⟨hg_mem item hitem, by rw [hg_inter item hitem]; exact hneW⟩
      · intro item₁ h₁ item₂ h₂ hEq
        simp only [Finset.mem_coe] at h₁ h₂
        dsimp only at hEq
        rw [dif_pos h₁, dif_pos h₂] at hEq
        have hW_eq : item₁.1.2 = item₂.1.2 := by
          rw [← hg_inter item₁ h₁, ← hg_inter item₂ h₂, hEq]
        have hi_eq : item₁.1.1 = item₂.1.1 := by
          have hm₁ := h₁; have hm₂ := h₂
          simp only [Idx, Finset.mem_product, Finset.mem_sigma, Finset.mem_erase,
            Finset.mem_powerset] at hm₁ hm₂
          obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hm₁.1.2.1
          have hw₁ : w ∈ B item₁.1.1 :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hm₁.1.2.2 hw))
          have hw₂ : w ∈ B item₂.1.1 :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hm₂.1.2.2 (hW_eq ▸ hw)))
          by_contra hne_i
          exact Finset.disjoint_left.1 (hpart_disj _ _ hne_i) hw₁ hw₂
        have hsigma_eq : item₁.1 = item₂.1 := by
          rcases item₁ with ⟨⟨i₁, W₁⟩, f₁⟩
          rcases item₂ with ⟨⟨i₂, W₂⟩, f₂⟩
          dsimp at hi_eq hW_eq
          subst hi_eq hW_eq
          rfl
        have hflag_eq : item₁.2 = item₂.2 := by
          have hf₁ := hg_flag item₁ h₁
          have hf₂ := hg_flag item₂ h₂
          rw [hEq, hsigma_eq] at hf₁
          have hiff : (item₁.2 = true) ↔ (item₂.2 = true) := hf₁.symm.trans hf₂
          exact Bool.eq_iff_iff.2 hiff
        exact Prod.ext hsigma_eq hflag_eq
    have hA_le : FullPairs.card ≤ (FullJ.filter (fun S => S ∩ Eall = ∅)).card :=
      Finset.card_le_card hClassA
    have hsplit_FullJ :
        (FullJ.filter (fun S => S ∩ Eall = ∅)).card +
          (FullJ.filter (fun S => S ∩ Eall ≠ ∅)).card = FullJ.card :=
      Finset.card_filter_add_card_filter_not (s := FullJ) _
    rw [hIdx_card] at hB_le
    have hGoal : FullPairs.card + 2 * ∑ i ∈ J, b i ≤ FullJ.card := by omega
    exact hGoal
  have hex_mate : ∀ i : Fin k, ((B i).erase (x i)).Nonempty := by
    intro i
    rw [← Finset.card_pos, Finset.card_erase_of_mem (hx_mem i)]
    have := hl_pos i
    omega
  let p₀ : Fin k → V := fun i => (hex_mate i).choose
  have hp₀_mem : ∀ i : Fin k, p₀ i ∈ (B i).erase (x i) := fun i => (hex_mate i).choose_spec
  constructor
  · have h1 := hDecomp p₀ hp₀_mem
    let P₀ : Fin k → Finset V := fun i => {x i, p₀ i}
    have hsum_eq :
        (∑ S ∈ (J.biUnion P₀).powerset.filter (fun S => ∀ i ∈ J, (S ∩ P₀ i).Nonempty),
          coeff G S) = (-1 : ℤ) ^ J.card := by
      convert sum_coeff_full_blocks G J P₀ ?_ ?_
      · intro i _ j _ hij
        have hPi : P₀ i ⊆ B i := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hzp
          · exact hx_mem i
          · rw [Finset.mem_singleton.1 hzp]; exact Finset.mem_of_mem_erase (hp₀_mem i)
        have hPj : P₀ j ⊆ B j := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hzp
          · exact hx_mem j
          · rw [Finset.mem_singleton.1 hzp]; exact Finset.mem_of_mem_erase (hp₀_mem j)
        exact (hpart_disj i j hij).mono hPi hPj
      · intro i _ hindP
        have hadj := hx_star i (p₀ i) (Finset.mem_of_mem_erase (hp₀_mem i))
          (Finset.mem_erase.1 (hp₀_mem i)).1
        exact hindP (by simp [P₀]) (by simp [P₀]) (G.ne_of_adj hadj) hadj
    have hsum_ne :
        (∑ S ∈ (J.biUnion P₀).powerset.filter (fun S => ∀ i ∈ J, (S ∩ P₀ i).Nonempty),
          coeff G S) ≠ 0 := by
      rw [hsum_eq]
      exact pow_ne_zero _ (by decide)
    obtain ⟨S₀, hS₀, hnz₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hpos : 1 ≤ ((J.biUnion (fun i => ({x i, p₀ i} : Finset V))).powerset.filter
        (fun S => (∀ i ∈ J, (S ∩ {x i, p₀ i}).Nonempty) ∧ coeff G S ≠ 0)).card := by
      refine Finset.card_pos.2 ⟨S₀, ?_⟩
      simp only [P₀, Finset.mem_filter, Finset.mem_powerset] at hS₀ ⊢
      exact ⟨hS₀.1, hS₀.2, hnz₀⟩
    change 1 + 2 * ∑ i ∈ J, b i ≤ FullJ.card
    omega
  · rintro ⟨p, hpJ, q, hqJ, hpq, u₀, hu₀B, w₀, hw₀B, hcross⟩
    let p₁ : Fin k → V := fun i =>
      if i = p then (if u₀ = x p then p₀ p else u₀)
      else if i = q then (if w₀ = x q then p₀ q else w₀)
      else p₀ i
    have hp₁_mem : ∀ i : Fin k, p₁ i ∈ (B i).erase (x i) := by
      intro i
      dsimp [p₁]
      by_cases hip : i = p
      · subst hip
        simp only [ite_true]
        split_ifs with hux
        · exact hp₀_mem i
        · exact Finset.mem_erase.2 ⟨hux, hu₀B⟩
      · simp only [if_neg hip]
        by_cases hiq : i = q
        · subst hiq
          simp only [ite_true]
          split_ifs with hwx
          · exact hp₀_mem i
          · exact Finset.mem_erase.2 ⟨hwx, hw₀B⟩
        · simp only [if_neg hiq]
          exact hp₀_mem i
    have h2 := hDecomp p₁ hp₁_mem
    let P₁ : Fin k → Finset V := fun i => {x i, p₁ i}
    let a' : V := if u₀ = x p then p₁ p else x p
    let b' : V := if w₀ = x q then p₁ q else x q
    have hPp : ({x p, p₁ p} : Finset V) = {u₀, a'} := by
      dsimp [a', p₁]
      by_cases hux : u₀ = x p
      · subst hux; simp
      · simp [hux, Finset.pair_comm]
    have hPq : ({x q, p₁ q} : Finset V) = {w₀, b'} := by
      dsimp [b', p₁]
      by_cases hwx : w₀ = x q
      · subst hwx; simp [hpq.symm]
      · simp [hpq.symm, hwx, Finset.pair_comm]
    have hadj_pair : ∀ i ∈ J, G.Adj (x i) (p₁ i) := fun i _ =>
      hx_star i (p₁ i) (Finset.mem_of_mem_erase (hp₁_mem i)) (Finset.mem_erase.1 (hp₁_mem i)).1
    have hadj_p : G.Adj u₀ a' := by
      dsimp [a']
      by_cases hux : u₀ = x p
      · subst hux; simp [hadj_pair p hpJ]
      · simp only [if_neg hux]
        exact (hx_star p u₀ hu₀B hux).symm
    have hadj_q : G.Adj w₀ b' := by
      dsimp [b']
      by_cases hwx : w₀ = x q
      · subst hwx; simp [hadj_pair q hqJ]
      · simp only [if_neg hwx]
        exact (hx_star q w₀ hw₀B hwx).symm
    have hdisj_P₁ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint ({x i, p₁ i} : Finset V) {x j, p₁ j} := by
      intro i _ j _ hij
      have hPi : ({x i, p₁ i} : Finset V) ⊆ B i := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzp
        · exact hx_mem i
        · rw [Finset.mem_singleton.1 hzp]; exact Finset.mem_of_mem_erase (hp₁_mem i)
      have hPj : ({x j, p₁ j} : Finset V) ⊆ B j := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzp
        · exact hx_mem j
        · rw [Finset.mem_singleton.1 hzp]; exact Finset.mem_of_mem_erase (hp₁_mem j)
      exact (hpart_disj i j hij).mono hPi hPj
    have h3 := three_full_supports_of_matched_pairs_cross_edge G J x p₁ hadj_pair hdisj_P₁
      hpJ hqJ hpq hPp hadj_p hPq hadj_q hcross
    have hEq_card :
        ((J.biUnion (fun i => ({x i, p₁ i} : Finset V))).powerset.filter
          (fun S => (∀ i ∈ J, (S ∩ {x i, p₁ i}).Nonempty) ∧ coeff G S ≠ 0)).card =
        ((J.biUnion (fun i => ({x i, p₁ i} : Finset V))).powerset.filter
          (fun S => (∀ i ∈ J, (S ∩ {x i, p₁ i}).Nonempty) ∧ coeff G S ≠ 0)).card := rfl
    refine le_trans ?_ h2
    refine Nat.add_le_add_right ?_ _
    convert h3

/-- In any connected simple graph `Q` on a finite nonempty vertex type `α`, at most
`2 ^ (|α| - 1) + 1` subsets of `α` are independent in `Q` (attained by the star `K_{1, |α|-1}`). -/
lemma indep_sets_le_of_connected {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (Q : SimpleGraph α) [DecidableRel Q.Adj] (hconn : Q.Connected) :
    (Finset.univ.filter (fun J : Finset α => Q.IsIndepSet (J : Set α))).card ≤
      2 ^ (Fintype.card α - 1) + 1 := by
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing α with
  | ind m ih =>
    have hm_pos : 1 ≤ m := by rw [← hn]; exact Fintype.card_pos
    rcases eq_or_lt_of_le hm_pos with rfl | hm2
    · calc
        (Finset.univ.filter (fun J : Finset α => Q.IsIndepSet (J : Set α))).card
            ≤ (Finset.univ : Finset (Finset α)).card := Finset.card_filter_le _ _
        _ = 2 ^ Fintype.card α := by simp
        _ = 2 ^ (1 - 1) + 1 := by rw [hn]; decide
    · haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨r⟩ := ‹Nonempty α›
      have hex_len : ∀ w : α, ∃ l : ℕ, ∃ p : Q.Walk r w, p.length = l := fun w =>
        ⟨(Classical.choice (hconn r w)).length, Classical.choice (hconn r w), rfl⟩
      classical
      let distR : α → ℕ := fun w => Nat.find (hex_len w)
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ distR Finset.univ_nonempty
      have hv_ne_r : v ≠ r := by
        obtain ⟨u, hur⟩ := exists_ne r
        have hu_pos : 1 ≤ distR u := by
          obtain ⟨p, hp⟩ := Nat.find_spec (hex_len u)
          cases p with
          | nil => exact (hur rfl).elim
          | cons _ _ =>
            change 1 ≤ Nat.find (hex_len u)
            rw [← hp]
            simp
        have hv_ge : distR u ≤ distR v := hv_max u (Finset.mem_univ u)
        intro hvr
        have hr0 : distR r = 0 := (Nat.find_eq_zero (hex_len r)).2 ⟨SimpleGraph.Walk.nil, rfl⟩
        have hle0 : distR u ≤ 0 := hr0 ▸ (hvr ▸ hv_ge)
        exact absurd (lt_of_lt_of_le hu_pos hle0) (lt_irrefl 0)
      have hex_nb : ∃ u : α, Q.Adj v u := by
        obtain ⟨p⟩ := hconn v r
        cases p with
        | nil => exact (hv_ne_r rfl).elim
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨u, hadj_vu⟩ := hex_nb
      have huv : u ≠ v := (Q.ne_of_adj hadj_vu).symm
      let β := {w : α // w ≠ v}
      let Q' : SimpleGraph β := Q.induce {w : α | w ≠ v}
      haveI : Nonempty β := ⟨⟨r, hv_ne_r.symm⟩⟩
      have hQ'_conn : Q'.Connected := by
        refine Q'.connected_iff_exists_forall_reachable.2 ⟨⟨r, hv_ne_r.symm⟩, ?_⟩
        rintro ⟨w, hw_ne_v⟩
        obtain ⟨p, hp_len⟩ := Nat.find_spec (hex_len w)
        have hv_not_supp : v ∉ p.support := by
          intro hvs
          let p₁ := p.takeUntil v hvs
          let p₂ := p.dropUntil v hvs
          have hlen_split : p₁.length + p₂.length = p.length := by
            rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
          have hp₂_pos : 1 ≤ p₂.length := by
            cases p₂ with
            | nil => exact (hw_ne_v rfl).elim
            | cons _ _ => simp
          have hlt_w : p₁.length < distR w := by
            change p.length = distR w at hp_len
            omega
          have hlt_v : p₁.length < distR v :=
            lt_of_lt_of_le hlt_w (hv_max w (Finset.mem_univ w))
          exact Nat.find_min (hex_len v) hlt_v ⟨p₁, rfl⟩
        have hreach : ∀ {x y : α} (q : Q.Walk x y) (_hq : v ∉ q.support)
            (hx : x ≠ v) (hy : y ≠ v),
            Q'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y q
          induction q with
          | @nil u₀ =>
            intro _ hx _
            exact SimpleGraph.Reachable.refl (G := Q') ⟨u₀, hx⟩
          | @cons x z y hadj q' ihq =>
            intro hq hx hy
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hq
            have hz : z ≠ v := fun hzv => hq.2 (hzv ▸ q'.start_mem_support)
            have hstep : Q'.Adj ⟨x, hx⟩ ⟨z, hz⟩ := hadj
            exact hstep.reachable.trans (ihq hq.2 hz hy)
        exact hreach p hv_not_supp hv_ne_r.symm hw_ne_v
      have hcard_β : Fintype.card β = m - 1 := by
        have := Fintype.card_subtype_compl (fun w : α => w = v)
        simp only [Fintype.card_unique] at this
        have hc : Fintype.card {w : α // ¬ (w = v)} = Fintype.card α - 1 := by omega
        simp [β, hn, hc]
      have hih := ih (m - 1) (by omega) Q' hQ'_conn hcard_β
      set IndQ := Finset.univ.filter (fun J : Finset α => Q.IsIndepSet (J : Set α))
      have hsplit :
          IndQ.card =
            (IndQ.filter (fun J => v ∉ J)).card + (IndQ.filter (fun J => v ∈ J)).card := by
        have h := Finset.card_filter_add_card_filter_not (s := IndQ) (fun J : Finset α => v ∈ J)
        omega
      have hbr1 :
          (IndQ.filter (fun J => v ∉ J)).card ≤
            (Finset.univ.filter (fun K : Finset β => Q'.IsIndepSet (K : Set β))).card := by
        refine Finset.card_le_card_of_injOn
          (fun J => Finset.univ.filter (fun z : β => z.val ∈ J)) ?_ ?_
        · intro J hJ
          simp only [IndQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hJ.1 ha hb (fun hval => hab (Subtype.ext hval))
        · intro J₁ hJ₁ J₂ hJ₂ hEq
          simp only [IndQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
          ext w
          by_cases hwv : w = v
          · subst hwv; simp [hJ₁.2, hJ₂.2]
          · have := congrArg (fun K : Finset β => (⟨w, hwv⟩ : β) ∈ K) hEq
            simpa using this
      have hbr2 : (IndQ.filter (fun J => v ∈ J)).card ≤ 2 ^ (m - 2) := by
        have hrem_card : ((Finset.univ \ ({v, u} : Finset α)).powerset).card = 2 ^ (m - 2) := by
          rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            hn, Finset.card_pair huv.symm]
        rw [← hrem_card]
        refine Finset.card_le_card_of_injOn (fun J => J.erase v) ?_ ?_
        · intro J hJ
          simp only [IndQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powerset] at hJ ⊢
          intro w hw
          rcases Finset.mem_erase.1 hw with ⟨hwv, hwJ⟩
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ w, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hwv, fun hwu => ?_⟩
          subst hwu
          exact hJ.1 hJ.2 hwJ huv.symm hadj_vu
        · intro J₁ hJ₁ J₂ hJ₂ hEq
          simp only [IndQ, Finset.mem_coe, Finset.mem_filter] at hJ₁ hJ₂
          dsimp at hEq
          rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, hEq]
      have hpow_m : 2 ^ (m - 1 - 1) + 2 ^ (m - 2) = 2 ^ (m - 1) := by
        have h1 : m - 1 - 1 = m - 2 := by omega
        have h2 : m - 1 = (m - 2) + 1 := by omega
        rw [h1, h2, pow_succ]
        ring
      omega

/-- **T04 Helper (`star_partition_connectivity_bound`):**
Global summing of `card_full_star_blocks` over all `J ⊆ Fin k` together with
`indep_sets_le_of_connected` on the connected block quotient graph `Q`. -/
theorem star_partition_card_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (k : ℕ) (hk : 2 ≤ k) (B : Fin k → Finset V) (x : Fin k → V)
    (hpart_cov : ∀ v : V, ∃ i : Fin k, v ∈ B i)
    (hpart_disj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j))
    (hx_mem : ∀ i : Fin k, x i ∈ B i)
    (hx_star : ∀ i : Fin k, ∀ v ∈ B i, v ≠ x i → G.Adj (x i) v)
    (hl_pos : ∀ i : Fin k, 2 ≤ (B i).card) :
    2 ^ k * (2 + ∑ i : Fin k, (2 ^ ((B i).card - 2) - 1)) - 2 ≤
      (Finset.univ.filter (fun S : Finset V => altSum G S ≠ 0)).card := by
  classical
  set b : Fin k → ℕ := fun i => 2 ^ ((B i).card - 2) - 1
  let Q : SimpleGraph (Fin k) :=
    SimpleGraph.fromRel (fun i j => ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w)
  have hQ_adj_iff : ∀ i j : Fin k,
      Q.Adj i j ↔ i ≠ j ∧ ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w := by
    intro i j
    simp only [Q, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hij, ⟨u, hu, w, hw, hadj⟩ | ⟨w, hw, u, hu, hadj⟩⟩
      · exact ⟨hij, u, hu, w, hw, hadj⟩
      · exact ⟨hij, u, hu, w, hw, hadj.symm⟩
    · rintro ⟨hij, u, hu, w, hw, hadj⟩
      exact ⟨hij, Or.inl ⟨u, hu, w, hw, hadj⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let blk : V → Fin k := fun v => (hpart_cov v).choose
  have hblk_mem : ∀ v : V, v ∈ B (blk v) := fun v => (hpart_cov v).choose_spec
  have hQ_conn : Q.Connected := by
    refine Q.connected_iff_exists_forall_reachable.2 ⟨⟨0, by omega⟩, fun j => ?_⟩
    obtain ⟨p⟩ := hconn (x ⟨0, by omega⟩) (x j)
    have hwalk : ∀ {y z : V} (q : G.Walk y z), Q.Reachable (blk y) (blk z) := by
      intro y z q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons y w z hadj q' ih =>
        by_cases hsame : blk y = blk w
        · rw [hsame]; exact ih
        · have hQadj : Q.Adj (blk y) (blk w) :=
            (hQ_adj_iff _ _).2 ⟨hsame, y, hblk_mem y, w, hblk_mem w, hadj⟩
          exact hQadj.reachable.trans ih
    have h0 : blk (x ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hpart_disj _ _ hne) (hblk_mem _) (hx_mem _)
    have hj : blk (x j) = j := by
      by_contra hne
      exact Finset.disjoint_left.1 (hpart_disj _ _ hne) (hblk_mem _) (hx_mem _)
    simpa [h0, hj] using hwalk p
  let occ : Finset V → Finset (Fin k) := fun S =>
    Finset.univ.filter (fun i : Fin k => (S ∩ B i).Nonempty)
  set NZ := Finset.univ.filter (fun S : Finset V => altSum G S ≠ 0)
  have hpart_NZ :
      NZ.card = ∑ J : Finset (Fin k), (NZ.filter (fun S => occ S = J)).card := by
    have hbi : NZ = Finset.univ.biUnion (fun J : Finset (Fin k) => NZ.filter (fun S => occ S = J)) := by
      ext S
      simp
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro J₁ _ J₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hslice_eq : ∀ J : Finset (Fin k),
      NZ.filter (fun S => occ S = J) =
        (J.biUnion B).powerset.filter
          (fun S => (∀ i ∈ J, (S ∩ B i).Nonempty) ∧ coeff G S ≠ 0) := by
    intro J
    ext S
    simp only [NZ, occ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      coeff_ne_zero_iff]
    constructor
    · rintro ⟨hnz, rfl⟩
      refine ⟨fun v hv => ?_, fun i hi => (Finset.mem_filter.1 hi).2, hnz⟩
      obtain ⟨i, hiB⟩ := hpart_cov v
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
        ⟨v, Finset.mem_inter.2 ⟨hv, hiB⟩⟩⟩, hiB⟩
    · rintro ⟨hSJ, hmeet, hnz⟩
      refine ⟨hnz, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv⟩
        rcases Finset.mem_inter.1 hv with ⟨hvS, hvi⟩
        obtain ⟨j, hjJ, hvj⟩ := Finset.mem_biUnion.1 (hSJ hvS)
        by_cases hij : i = j
        · exact hij ▸ hjJ
        · exact (Finset.disjoint_left.1 (hpart_disj i j hij) hvi hvj).elim
      · exact hmeet i
  have hempty_card : (NZ.filter (fun S => occ S = ∅)).card = 1 := by
    rw [hslice_eq ∅]
    have hset :
        ((∅ : Finset (Fin k)).biUnion B).powerset.filter
            (fun S => (∀ i ∈ (∅ : Finset (Fin k)), (S ∩ B i).Nonempty) ∧ coeff G S ≠ 0) = {∅} := by
      ext S
      simp +contextual
    rw [hset, Finset.card_singleton]
  have hslice_lb : ∀ J : Finset (Fin k),
      (1 + 2 * ∑ i ∈ J, b i) + (if ¬ Q.IsIndepSet (J : Set (Fin k)) then 2 else 0) ≤
        (NZ.filter (fun S => occ S = J)).card := by
    intro J
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · have hind0 : Q.IsIndepSet ((∅ : Finset (Fin k)) : Set (Fin k)) := by
        intro a ha; simp at ha
      rw [if_neg (not_not.2 hind0)]
      simp [hempty_card]
    · rw [hslice_eq J]
      have hloc := card_full_star_blocks G B x hpart_disj hx_mem hx_star hl_pos J hJne
      dsimp only at hloc
      by_cases hindJ : Q.IsIndepSet (J : Set (Fin k))
      · rw [if_neg (not_not.2 hindJ), add_zero]
        exact hloc.1
      · rw [if_pos hindJ]
        have hcross : ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ ∃ u ∈ B p, ∃ w ∈ B q, G.Adj u w := by
          unfold SimpleGraph.IsIndepSet Set.Pairwise at hindJ
          push_neg at hindJ
          rcases hindJ with ⟨p, hpJ, q, hqJ, hpq, hadjQ⟩
          exact ⟨p, hpJ, q, hqJ, hpq, ((hQ_adj_iff p q).1 hadjQ).2⟩
        have h3 := hloc.2 hcross
        dsimp [b] at h3 ⊢
        omega
  have hsum_lb := Finset.sum_le_sum (s := Finset.univ) (fun J _ => hslice_lb J)
  rw [← hpart_NZ] at hsum_lb
  have hsum1 : (∑ _J : Finset (Fin k), (1 : ℕ)) = 2 ^ k := by simp
  have hsum_b :
      (∑ J : Finset (Fin k), 2 * ∑ i ∈ J, b i) = 2 ^ k * ∑ i : Fin k, b i := by
    rw [← Finset.mul_sum]
    have hswap :
        (∑ J : Finset (Fin k), ∑ i ∈ J, b i) =
          ∑ i : Fin k, ∑ _J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J), b i := by
      have h1 : ∀ J : Finset (Fin k),
          (∑ i ∈ J, b i) = ∑ i : Fin k, if i ∈ J then b i else 0 := by
        intro J
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_filter]
    rw [hswap]
    have hhalf : ∀ i : Fin k,
        (Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J)).card = 2 ^ (k - 1) := by
      intro i
      have hrem : ((Finset.univ.erase i : Finset (Fin k)).powerset).card = 2 ^ (k - 1) := by
        rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [← hrem]
      refine Finset.card_bij (fun J _ => J.erase i) ?_ ?_ ?_
      · intro J _
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase i (Finset.subset_univ J)
      · intro J₁ hJ₁ J₂ hJ₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
        rw [← Finset.insert_erase hJ₁, ← Finset.insert_erase hJ₂, hEq]
      · intro K hK
        have hiK : i ∉ K := fun h => (Finset.mem_erase.1 (Finset.mem_powerset.1 hK h)).1 rfl
        exact ⟨insert i K, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self i K⟩,
          Finset.erase_insert hiK⟩
    have hconst :
        (∑ i : Fin k, ∑ _J ∈ Finset.univ.filter (fun J : Finset (Fin k) => i ∈ J), b i) =
          2 ^ (k - 1) * ∑ i : Fin k, b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_const, hhalf i, smul_eq_mul]
    rw [hconst, ← mul_assoc]
    have h2pow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 2 [this]; rw [pow_succ]; ring
    rw [h2pow]
  have hsum_ind :
      2 ^ k - 2 ≤ ∑ J : Finset (Fin k), (if ¬ Q.IsIndepSet (J : Set (Fin k)) then 2 else 0) := by
    have hQ_ub := indep_sets_le_of_connected Q hQ_conn
    rw [Fintype.card_fin] at hQ_ub
    set indCnt := (Finset.univ.filter (fun J : Finset (Fin k) => Q.IsIndepSet (J : Set (Fin k)))).card
    have hcomp :
        indCnt + (Finset.univ.filter (fun J : Finset (Fin k) => ¬ Q.IsIndepSet (J : Set (Fin k)))).card =
          2 ^ k := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Finset (Fin k))))
        (fun J : Finset (Fin k) => Q.IsIndepSet (J : Set (Fin k)))
      simpa using this
    have heval :
        (∑ J : Finset (Fin k), (if ¬ Q.IsIndepSet (J : Set (Fin k)) then (2 : ℕ) else 0)) =
          2 * (Finset.univ.filter (fun J : Finset (Fin k) => ¬ Q.IsIndepSet (J : Set (Fin k)))).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [heval]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ]; ring
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum_b] at hsum_lb
  have h2k_ge : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  set Bsum := ∑ i : Fin k, b i
  have hexp : 2 ^ k * (2 + Bsum) = 2 ^ k + 2 ^ k + 2 ^ k * Bsum := by ring
  omega

end MatchedPairsAndStarBlocks

end FormalOeisA402716
