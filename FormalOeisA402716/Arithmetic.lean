/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Pure discrete-convexity and arithmetic comparison lemmas for `OeisA402716`:
proves that whenever `k ≥ 2`, `l : Fin k → ℕ` has `∀ i, 1 ≤ l i`, `∃ i₀, l i₀ = 1`,
and `n = k + ∑ i, l i`, the star-partition lower bound
  `2 ^ k * (2 + ∑ i, (2 ^ (l i - 1) - 1)) - 2`
dominates `1 + F(k'; l')` for an explicit valid clique-with-leaves configuration `(k', l')`.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace FormalOeisA402716

/-- Target clique-with-leaves term count `2^k - k - 1 + 2^{k-1} * ∑ i, (2^{l_i} - 1)`. -/
def cliqueLeavesVal (k : ℕ) (l : Fin k → ℕ) : ℕ :=
  2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i : Fin k, (2 ^ l i - 1)

/-- Elementary `2^m ≥ m + 1` for all `m : ℕ`. -/
lemma nat_add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    calc
      m + 1 + 1 ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

/-- Cardinality of `{t : Fin n | t.val < m}` when `m ≤ n`. -/
lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun t : Fin n => t.val < m)).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun (t : Fin n) _ => t.val) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact Finset.mem_range.2 ht
  · intro t₁ _ t₂ _ hEq
    exact Fin.ext hEq
  · intro x hx
    have hxm : x < m := Finset.mem_range.1 hx
    refine ⟨⟨x, lt_of_lt_of_le hxm hm⟩, ?_, rfl⟩
    simp [hxm]

/-- Cardinality of `{t : Fin n | m ≤ t.val}` when `m ≤ n`. -/
lemma card_fin_filter_ge {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun t : Fin n => m ≤ t.val)).card = n - m := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun t : Fin n => t.val < m)
  have hEq :
      (Finset.univ.filter (fun t : Fin n => ¬ (t.val < m))) =
        Finset.univ.filter (fun t : Fin n => m ≤ t.val) := by
    ext t; simp
  rw [card_fin_filter_lt hm, hEq, Finset.card_univ, Fintype.card_fin] at hcomp
  omega

/-- Exact secant-line convexity inequality for `x ↦ 2^x` through `(q, 2^q)` and `(q+1, 2^{q+1})`,
stated without subtraction: `2^q + x * 2^q ≤ 2^x + q * 2^q` for all `q, x : ℕ`. -/
lemma secant_two_pow_le (q x : ℕ) : 2 ^ q + x * 2 ^ q ≤ 2 ^ x + q * 2 ^ q := by
  rcases lt_trichotomy x q with hlt | rfl | hgt
  · have hle : 1 + x ≤ q := by omega
    have hmul : (1 + x) * 2 ^ q ≤ q * 2 ^ q := Nat.mul_le_mul_right (2 ^ q) hle
    have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
    calc
      2 ^ q + x * 2 ^ q = (1 + x) * 2 ^ q := by ring
      _ ≤ q * 2 ^ q := hmul
      _ ≤ 2 ^ x + q * 2 ^ q := by omega
  · omega
  · obtain ⟨d, rfl⟩ : ∃ d, x = q + 1 + d := ⟨x - q - 1, by omega⟩
    have hd : d + 2 ≤ 2 ^ (d + 1) := by
      have h1 := nat_add_one_le_two_pow (d + 1)
      omega
    have hmul : (d + 2) * 2 ^ q ≤ 2 ^ (d + 1) * 2 ^ q := Nat.mul_le_mul_right (2 ^ q) hd
    calc
      2 ^ q + (q + 1 + d) * 2 ^ q = (d + 2) * 2 ^ q + q * 2 ^ q := by ring
      _ ≤ 2 ^ (d + 1) * 2 ^ q + q * 2 ^ q := by omega
      _ = 2 ^ (q + 1 + d) + q * 2 ^ q := by
        have hp : 2 ^ (d + 1) * 2 ^ q = 2 ^ (q + 1 + d) := by
          rw [← pow_add]
          congr 1
          omega
        omega

/-- Summing `secant_two_pow_le` over `h ≥ 1` positive integers `a : Fin h → ℕ` (`∀ j, 1 ≤ a j`)
with sum `S = ∑ j, a j`, where `q = S / h` and `r = S % h`:
`(h + r) * 2 ^ (q - 1) ≤ ∑ j, 2 ^ (a j - 1)`. -/
lemma balanced_sum_two_pow_pred_le {h : ℕ} (hh : 1 ≤ h) (a : Fin h → ℕ)
    (ha : ∀ j, 1 ≤ a j) :
    (h + (∑ j, a j) % h) * 2 ^ ((∑ j, a j) / h - 1) ≤ ∑ j : Fin h, 2 ^ (a j - 1) := by
  set S := ∑ j : Fin h, a j
  have hS_ge : h ≤ S := by
    calc
      h = ∑ _j : Fin h, 1 := by simp
      _ ≤ ∑ j : Fin h, a j := Finset.sum_le_sum (fun j _ => ha j)
  set q := S / h
  set r := S % h
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hdiv : q * h + r = S := by
    calc
      q * h + r = h * (S / h) + S % h := by dsimp [q, r]; ring
      _ = S := Nat.div_add_mod S h
  have hsum_pred : ∑ j : Fin h, (a j - 1) = S - h := by
    have h1 : (∑ j : Fin h, (a j - 1)) + h = S := by
      calc
        (∑ j : Fin h, (a j - 1)) + h
            = (∑ j : Fin h, (a j - 1)) + ∑ _j : Fin h, 1 := by simp
        _ = ∑ j : Fin h, (a j - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ j : Fin h, a j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := ha j
          omega
    omega
  have hpoint : ∀ j : Fin h,
      2 ^ (q - 1) + (a j - 1) * 2 ^ (q - 1) ≤
        2 ^ (a j - 1) + (q - 1) * 2 ^ (q - 1) := fun j =>
    secant_two_pow_le (q - 1) (a j - 1)
  have hsum_sec := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  have hL :
      ∑ j : Fin h, (2 ^ (q - 1) + (a j - 1) * 2 ^ (q - 1)) =
        (h + (S - h)) * 2 ^ (q - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pred]
    simp [add_mul]
  have hR :
      ∑ j : Fin h, (2 ^ (a j - 1) + (q - 1) * 2 ^ (q - 1)) =
        (∑ j : Fin h, 2 ^ (a j - 1)) + h * (q - 1) * 2 ^ (q - 1) := by
    rw [Finset.sum_add_distrib]
    simp [mul_assoc]
  rw [hL, hR] at hsum_sec
  have hident : h + (S - h) = h * (q - 1) + (h + r) := by
    have hq1 : h * (q - 1) + h = q * h := by
      calc
        h * (q - 1) + h = h * (q - 1 + 1) := by ring
        _ = h * q := by rw [Nat.sub_add_cancel hq_pos]
        _ = q * h := by ring
    omega
  rw [hident, add_mul] at hsum_sec
  omega

/-- Balanced composition of `M` into `j` parts (`r = M % j` parts of `M / j + 1`
and `j - r` parts of `M / j`). -/
def balVec (j M : ℕ) (t : Fin j) : ℕ :=
  if t.val < M % j then M / j + 1 else M / j

lemma sum_balVec (j M : ℕ) (hj : 1 ≤ j) :
    ∑ t : Fin j, balVec j M t = M := by
  unfold balVec
  set q := M / j
  set r := M % j
  have hr_lt : r < j := Nat.mod_lt M (by omega)
  have hsplit :
      (∑ t : Fin j, (if t.val < r then q + 1 else q)) =
        (∑ _t : Fin j, q) + ∑ t : Fin j, (if t.val < r then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> omega
  rw [hsplit]
  have hcard : (∑ t : Fin j, (if t.val < r then (1 : ℕ) else 0)) = r := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    exact card_fin_filter_lt (le_of_lt hr_lt)
  rw [hcard]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  dsimp [q, r]
  exact Nat.div_add_mod M j

lemma sum_two_pow_balVec (j M : ℕ) (hj : 1 ≤ j) :
    ∑ t : Fin j, 2 ^ balVec j M t =
      (j - M % j) * 2 ^ (M / j) + (M % j) * 2 ^ (M / j + 1) := by
  unfold balVec
  set q := M / j
  set r := M % j
  have hr_lt : r < j := Nat.mod_lt M (by omega)
  have hsplit :
      (∑ t : Fin j, 2 ^ (if t.val < r then q + 1 else q)) =
        (∑ _t : Fin j, 2 ^ q) + ∑ t : Fin j, (if t.val < r then 2 ^ q else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> simp [pow_succ]; ring
  rw [hsplit]
  have hfilt : (∑ t : Fin j, (if t.val < r then 2 ^ q else 0)) = r * 2 ^ q := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      card_fin_filter_lt (le_of_lt hr_lt)]
  rw [hfilt]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hr_le : r ≤ j := le_of_lt hr_lt
  calc
    j * 2 ^ q + r * 2 ^ q = (j - r + r) * 2 ^ q + r * 2 ^ q := by rw [Nat.sub_add_cancel hr_le]
    _ = (j - r) * 2 ^ q + r * 2 ^ (q + 1) := by rw [pow_succ]; ring

/-- Closed-form integer check for `2 * k ≤ n ≤ 3 * k - 2` (`n = 2 * k + r`, `0 ≤ r ≤ k - 2`)
using `j = (k + 1) / 2` centers. -/
def smallRegimeOk (k r : ℕ) : Bool :=
  let n := 2 * k + r
  let j := (k + 1) / 2
  let M := n - j
  let q := M / j
  let rem := M % j
  let sumPowSubOne := (j - rem) * 2 ^ q + rem * 2 ^ (q + 1) - j
  let ub := 1 + (2 ^ j - j - 1 + 2 ^ (j - 1) * sumPowSubOne)
  let lb := 2 ^ k * (2 + r) - 2
  decide (ub ≤ lb)

lemma smallRegimeOk_three_to_fifteen :
    ∀ k : Fin 16, 3 ≤ k.val → ∀ r : Fin 16, r.val + 2 ≤ k.val →
      smallRegimeOk k.val r.val = true := by
  decide

/-- Helper inductive bound on `m ≥ 8`:
`2 ^ m + 31 * m * 2 ^ (m - 1) ≤ 2 ^ (2 * m) - 2`. -/
lemma half_centers_even_exp_bound (d : ℕ) :
    2 ^ (8 + d) + 31 * (8 + d) * 2 ^ (8 + d - 1) ≤ 2 ^ (2 * (8 + d)) - 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hpos : 1 ≤ 2 ^ (8 + d - 1) := Nat.one_le_pow _ 2 (by decide)
    have hstep :
        2 ^ (8 + (d + 1)) + 31 * (8 + (d + 1)) * 2 ^ (8 + (d + 1) - 1) ≤
          4 * (2 ^ (8 + d) + 31 * (8 + d) * 2 ^ (8 + d - 1)) := by
      set P := 2 ^ (8 + d - 1)
      have hP1 : 2 ^ (8 + d) = 2 * P := by
        have : 8 + d = (8 + d - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      have hP2 : 2 ^ (8 + (d + 1) - 1) = 2 * P := by
        have : 8 + (d + 1) - 1 = (8 + d - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      have hP3 : 2 ^ (8 + (d + 1)) = 4 * P := by
        have : 8 + (d + 1) = (8 + d) + 1 := by omega
        rw [this, pow_succ, hP1]; ring
      rw [hP1, hP2, hP3]
      nlinarith
    have hpow4 : 2 ^ (2 * (8 + (d + 1))) = 4 * 2 ^ (2 * (8 + d)) := by
      have : 2 * (8 + (d + 1)) = 2 * (8 + d) + 2 := by omega
      rw [this, pow_add]; ring
    have hbig : 8 ≤ 2 ^ (2 * (8 + d)) := by
      have : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ 2 (by decide)
      have : 2 ^ (2 * (8 + d)) = 2 ^ 16 * 2 ^ (2 * d) := by
        rw [← pow_add]; congr 1; omega
      omega
    omega

/-- Inductive growth bound for `k ≥ 16`: with `j = (k + 1) / 2`,
`2 ^ j + 31 * j * 2 ^ (j - 1) ≤ 2 ^ (k + 1) - 2`. -/
lemma large_k_half_centers_bound (k : ℕ) (hk : 16 ≤ k) :
    2 ^ ((k + 1) / 2) + 31 * ((k + 1) / 2) * 2 ^ ((k + 1) / 2 - 1) ≤
      2 ^ (k + 1) - 2 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · have hm : 8 ≤ m := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    obtain ⟨d, rfl⟩ : ∃ d, m = 8 + d := ⟨m - 8, by omega⟩
    have h1 := half_centers_even_exp_bound d
    have h2 : 2 ^ (2 * (8 + d)) ≤ 2 ^ (2 * (8 + d) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hm : 8 ≤ m + 1 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    obtain ⟨d, hd_eq⟩ : ∃ d, m + 1 = 8 + d := ⟨m + 1 - 8, by omega⟩
    have hm_eq : 2 * m + 1 + 1 = 2 * (8 + d) := by omega
    rw [hm_eq, hd_eq]
    exact half_centers_even_exp_bound d

/-- Master arithmetic comparison closing Case 1 (`∃ i₀, l i₀ = 1`) for all `k ≥ 2` and `n`. -/
theorem case1_one_leaf_arithmetic_bound
    (k n : ℕ) (hk : 2 ≤ k) (l : Fin k → ℕ)
    (hl_pos : ∀ i, 1 ≤ l i) (hone : ∃ i₀, l i₀ = 1)
    (hn : k + ∑ i : Fin k, l i = n) :
    ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ n ∧ ∃ l' : Fin k' → ℕ,
      (∑ i, l' i) = n - k' ∧
      1 + cliqueLeavesVal k' l' ≤
        2 ^ k * (2 + ∑ i : Fin k, (2 ^ (l i - 1) - 1)) - 2 := by
  obtain ⟨i₀, hi₀⟩ := hone
  rcases eq_or_lt_of_le hk with rfl | hk3
  · refine ⟨2, by omega, ?_, l, by omega, ?_⟩
    · have hsum_pos : 2 ≤ ∑ i : Fin 2, l i := by
        have := hl_pos 0; have := hl_pos 1
        simp [Fin.sum_univ_two]; omega
      omega
    · unfold cliqueLeavesVal
      fin_cases i₀
      · have h0 : l 0 = 1 := hi₀
        have h1 : 1 ≤ l 1 := hl_pos 1
        have hp1 : 1 ≤ 2 ^ (l 1 - 1) := Nat.one_le_pow _ 2 (by decide)
        have hp2 : 2 ^ l 1 = 2 * 2 ^ (l 1 - 1) := by
          have : l 1 = (l 1 - 1) + 1 := by omega
          nth_rw 1 [this]; rw [pow_succ]; ring
        simp [Fin.sum_univ_two, h0]
        omega
      · have h1 : l 1 = 1 := hi₀
        have h0 : 1 ≤ l 0 := hl_pos 0
        have hp1 : 1 ≤ 2 ^ (l 0 - 1) := Nat.one_le_pow _ 2 (by decide)
        have hp2 : 2 ^ l 0 = 2 * 2 ^ (l 0 - 1) := by
          have : l 0 = (l 0 - 1) + 1 := by omega
          nth_rw 1 [this]; rw [pow_succ]; ring
        simp [Fin.sum_univ_two, h1]
        omega
  -- Now k ≥ 3: isolate the h = k - 1 remaining coordinates via Fin.succAbove i₀
  set h := k - 1
  have hh2 : 2 ≤ h := by omega
  have hk_eq : h + 1 = k := by omega
  let e : Fin (h + 1) ≃ Fin k := finCongr hk_eq
  let i₀' : Fin (h + 1) := e.symm i₀
  let a : Fin h → ℕ := fun j => l (e (i₀'.succAbove j))
  have ha_pos : ∀ j : Fin h, 1 ≤ a j := fun j => hl_pos _
  have hsum_l : ∑ i : Fin k, l i = 1 + ∑ j : Fin h, a j := by
    have h1 : ∑ i : Fin k, l i = ∑ x : Fin (h + 1), l (e x) :=
      (Equiv.sum_comp e l).symm
    rw [h1, Fin.sum_univ_succAbove _ i₀']
    have hi₀_val : l (e i₀') = 1 := by simp [i₀', e, hi₀]
    rw [hi₀_val]
  have hsum_b :
      ∑ i : Fin k, (2 ^ (l i - 1) - 1) = (∑ j : Fin h, 2 ^ (a j - 1)) - h := by
    have h1 : ∑ i : Fin k, (2 ^ (l i - 1) - 1) =
        ∑ x : Fin (h + 1), (2 ^ (l (e x) - 1) - 1) :=
      (Equiv.sum_comp e (fun t => 2 ^ (l t - 1) - 1)).symm
    rw [h1, Fin.sum_univ_succAbove _ i₀']
    have hi₀_val : l (e i₀') = 1 := by simp [i₀', e, hi₀]
    rw [hi₀_val]
    simp only [Nat.sub_self, pow_zero, zero_add]
    change (∑ j : Fin h, (2 ^ (a j - 1) - 1)) = (∑ j : Fin h, 2 ^ (a j - 1)) - h
    have hadd : (∑ j : Fin h, (2 ^ (a j - 1) - 1)) + h = ∑ j : Fin h, 2 ^ (a j - 1) := by
      calc
        (∑ j : Fin h, (2 ^ (a j - 1) - 1)) + h
            = (∑ j : Fin h, (2 ^ (a j - 1) - 1)) + ∑ _j : Fin h, 1 := by simp
        _ = ∑ j : Fin h, (2 ^ (a j - 1) - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ j : Fin h, 2 ^ (a j - 1) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have : 1 ≤ 2 ^ (a j - 1) := Nat.one_le_pow _ 2 (by decide)
          omega
    omega
  set S := ∑ j : Fin h, a j
  have hS_ge : h ≤ S := by
    calc
      h = ∑ _j : Fin h, 1 := by simp
      _ ≤ ∑ j : Fin h, a j := Finset.sum_le_sum (fun j _ => ha_pos j)
  have hn_eq : n = k + 1 + S := by omega
  set q := S / h
  set r := S % h
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hr_lt : r < h := Nat.mod_lt S (by omega)
  have hS_div : q * h + r = S := by
    calc
      q * h + r = h * (S / h) + S % h := by dsimp [q, r]; ring
      _ = S := Nat.div_add_mod S h
  have hsec := balanced_sum_two_pow_pred_le (by omega : 1 ≤ h) a ha_pos
  change (h + r) * 2 ^ (q - 1) ≤ ∑ j : Fin h, 2 ^ (a j - 1) at hsec
  rcases eq_or_lt_of_le hq_pos with hq1 | hq2
  · -- Subcase B: q = 1
    have hq_eq : q = 1 := hq1.symm
    have hS_eq : S = h + r := by
      have : 1 * h + r = S := by rw [← hq_eq]; exact hS_div
      omega
    have hn_2k : n = 2 * k + r := by omega
    have hlb_ge : 2 ^ k * (2 + r) - 2 ≤
        2 ^ k * (2 + ∑ i : Fin k, (2 ^ (l i - 1) - 1)) - 2 := by
      have h1 : (h + r) ≤ ∑ j : Fin h, 2 ^ (a j - 1) := by
        simpa [hq_eq] using hsec
      have h2 : r ≤ ∑ i : Fin k, (2 ^ (l i - 1) - 1) := by omega
      have h3 : 2 ^ k * (2 + r) ≤ 2 ^ k * (2 + ∑ i : Fin k, (2 ^ (l i - 1) - 1)) :=
        Nat.mul_le_mul_left (2 ^ k) (by omega)
      omega
    set j := (k + 1) / 2
    have hj_pos : 1 ≤ j := by omega
    have hj_le_n : j ≤ n := by omega
    let l' : Fin j → ℕ := balVec j (n - j)
    refine ⟨j, hj_pos, hj_le_n, l', sum_balVec j (n - j) hj_pos, ?_⟩
    suffices hub : 1 + cliqueLeavesVal j l' ≤ 2 ^ k * (2 + r) - 2 by
      exact le_trans hub hlb_ge
    have hsum_pow_l' :
        ∑ t : Fin j, (2 ^ l' t - 1) =
          (j - (n - j) % j) * 2 ^ ((n - j) / j) + ((n - j) % j) * 2 ^ ((n - j) / j + 1) - j := by
      have hadd : (∑ t : Fin j, (2 ^ l' t - 1)) + j = ∑ t : Fin j, 2 ^ l' t := by
        calc
          (∑ t : Fin j, (2 ^ l' t - 1)) + j
              = (∑ t : Fin j, (2 ^ l' t - 1)) + ∑ _t : Fin j, 1 := by simp
          _ = ∑ t : Fin j, (2 ^ l' t - 1 + 1) := by rw [← Finset.sum_add_distrib]
          _ = ∑ t : Fin j, 2 ^ l' t := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have : 1 ≤ 2 ^ l' t := Nat.one_le_pow _ 2 (by decide)
            omega
      rw [sum_two_pow_balVec j (n - j) hj_pos] at hadd
      omega
    by_cases hk15 : k ≤ 15
    · have hk3' : 3 ≤ k := by omega
      have hr_le : r + 2 ≤ k := by omega
      have hok := smallRegimeOk_three_to_fifteen ⟨k, by omega⟩ hk3' ⟨r, by omega⟩ hr_le
      unfold smallRegimeOk at hok
      simp only [decide_eq_true_eq] at hok
      unfold cliqueLeavesVal
      rw [hsum_pow_l']
      dsimp [j] at hok ⊢
      rw [hn_2k]
      exact hok
    · have hk16 : 16 ≤ k := by omega
      have hM_lt : n - j < 5 * j := by omega
      have hlt_pow : ∀ t : Fin j, 2 ^ l' t - 1 ≤ 31 := by
        intro t
        have hq_le : (n - j) / j ≤ 4 := by
          have : (n - j) / j < 5 := (Nat.div_lt_iff_lt_mul (by omega)).2 hM_lt
          omega
        have hlt_t : l' t ≤ 5 := by
          unfold l' balVec
          split_ifs <;> omega
        have hp : 2 ^ l' t ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hlt_t
        omega
      have hsum_31 : ∑ t : Fin j, (2 ^ l' t - 1) ≤ j * 31 := by
        calc
          ∑ t : Fin j, (2 ^ l' t - 1) ≤ ∑ _t : Fin j, 31 :=
            Finset.sum_le_sum (fun t _ => hlt_pow t)
          _ = j * 31 := by simp
      have hj_lt_pow : j + 1 ≤ 2 ^ j := nat_add_one_le_two_pow j
      have hub1 : 1 + cliqueLeavesVal j l' ≤ 2 ^ j + 31 * j * 2 ^ (j - 1) := by
        unfold cliqueLeavesVal
        have hmul : 2 ^ (j - 1) * ∑ t : Fin j, (2 ^ l' t - 1) ≤ 2 ^ (j - 1) * (j * 31) :=
          Nat.mul_le_mul_left _ hsum_31
        have hmul_eq : 2 ^ (j - 1) * (j * 31) = 31 * j * 2 ^ (j - 1) := by ring
        omega
      have hub2 := large_k_half_centers_bound k hk16
      have hlb2 : 2 ^ (k + 1) - 2 ≤ 2 ^ k * (2 + r) - 2 := by
        have : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
        have : 2 ^ k * 2 ≤ 2 ^ k * (2 + r) := Nat.mul_le_mul_left _ (by omega)
        omega
      exact le_trans hub1 (le_trans hub2 hlb2)
  · -- Subcase A: q ≥ 2
    let base : Fin h → ℕ := fun t => if t.val < h - r then q else q + 1
    let l' : Fin h → ℕ := fun t => if t.val < 2 then base t + 1 else base t
    have hhr_le : h - r ≤ h := Nat.sub_le h r
    have hr_le_h : r ≤ h := le_of_lt hr_lt
    have hsum_base : ∑ t : Fin h, base t = S := by
      unfold base
      have hadd :
          (∑ t : Fin h, (if t.val < h - r then q else q + 1)) +
            (∑ t : Fin h, (if t.val < h - r then 1 else 0)) =
            ∑ _t : Fin h, (q + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        split_ifs <;> omega
      have hcnt : (∑ t : Fin h, (if t.val < h - r then (1 : ℕ) else 0)) = h - r := by
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        exact card_fin_filter_lt hhr_le
      rw [hcnt] at hadd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      have hmul : h * (q + 1) = q * h + h := by ring
      omega
    have hsum_l' : ∑ t : Fin h, l' t = n - h := by
      have hsplit :
          ∑ t : Fin h, l' t = (∑ t : Fin h, base t) +
            ∑ t : Fin h, (if t.val < 2 then 1 else 0) := by
        unfold l'
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        split_ifs <;> omega
      have hcnt2 : (∑ t : Fin h, (if t.val < 2 then (1 : ℕ) else 0)) = 2 := by
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        exact card_fin_filter_lt hh2
      rw [hsplit, hsum_base, hcnt2]
      omega
    refine ⟨h, by omega, by omega, l', hsum_l', ?_⟩
    have hpow_base : ∑ t : Fin h, 2 ^ base t = 2 * ((h + r) * 2 ^ (q - 1)) := by
      unfold base
      have hadd :
          (∑ t : Fin h, 2 ^ (if t.val < h - r then q else q + 1)) +
            (∑ t : Fin h, (if t.val < h - r then 2 ^ q else 0)) =
            ∑ _t : Fin h, 2 ^ (q + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        split_ifs <;> simp [pow_succ]; ring
      have hcnt : (∑ t : Fin h, (if t.val < h - r then 2 ^ q else 0)) = (h - r) * 2 ^ q := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_fin_filter_lt hhr_le]
      rw [hcnt] at hadd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      set Pq := 2 ^ (q - 1)
      have hq_pow : 2 ^ q = 2 * Pq := by
        have : q = (q - 1) + 1 := by omega
        nth_rw 1 [this]; rw [pow_succ]; ring
      have hq_pow1 : 2 ^ (q + 1) = 4 * Pq := by
        rw [pow_succ, hq_pow]; ring
      rw [hq_pow, hq_pow1] at hadd
      set d_hr := h - r
      have hh_eq : h = d_hr + r := (Nat.sub_add_cancel hr_le_h).symm
      rw [hh_eq] at hadd ⊢
      linarith
    have hpow_cancel :
        2 * (∑ t : Fin h, 2 ^ base t) =
          (∑ t : Fin h, 2 ^ l' t) +
            ∑ t : Fin h, (if 2 ≤ t.val then 2 ^ base t else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold l'
      by_cases ht : t.val < 2
      · have hnot : ¬ (2 ≤ t.val) := by omega
        simp [ht, hnot, pow_succ]; ring
      · have hge : 2 ≤ t.val := by omega
        simp [ht, hge]; ring
    have htail_ge :
        3 * (h - 2) ≤ ∑ t : Fin h, (if 2 ≤ t.val then 2 ^ base t else 0) := by
      have hge4 : ∀ t : Fin h, (if 2 ≤ t.val then 4 else 0) ≤
          (if 2 ≤ t.val then 2 ^ base t else 0) := by
        intro t
        split_ifs with ht
        · have hb : 2 ≤ base t := by
            unfold base; split_ifs <;> omega
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ base t := Nat.pow_le_pow_right (by decide) hb
        · exact le_rfl
      have hsum4 := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hge4 t)
      have hcnt_tail :
          (∑ t : Fin h, (if 2 ≤ t.val then (4 : ℕ) else 0)) = (h - 2) * 4 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_fin_filter_ge hh2]
      rw [hcnt_tail] at hsum4
      omega
    have hsum_pow_l'_sub :
        (∑ t : Fin h, (2 ^ l' t - 1)) + h = ∑ t : Fin h, 2 ^ l' t := by
      calc
        (∑ t : Fin h, (2 ^ l' t - 1)) + h
            = (∑ t : Fin h, (2 ^ l' t - 1)) + ∑ _t : Fin h, 1 := by simp
        _ = ∑ t : Fin h, (2 ^ l' t - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ t : Fin h, 2 ^ l' t := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          have : 1 ≤ 2 ^ l' t := Nat.one_le_pow _ 2 (by decide)
          omega
    unfold cliqueLeavesVal
    set Ph := 2 ^ (h - 1)
    have h2h_pow : 2 ^ h = 2 * Ph := by
      have : h = (h - 1) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ]; ring
    have h2k_pow : 2 ^ k = 4 * Ph := by
      rw [← hk_eq, pow_succ, h2h_pow]; ring
    have hh_lt_pow : h + 1 ≤ 2 ^ h := nat_add_one_le_two_pow h
    have hA_ge : 2 * h ≤ (h + r) * 2 ^ (q - 1) := by
      have : 2 ≤ 2 ^ (q - 1) := by
        calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    set X := ∑ t : Fin h, (2 ^ l' t - 1)
    set A0 := (h + r) * 2 ^ (q - 1)
    have h3 : 2 + X ≤ 4 * (2 + (A0 - h)) := by
      omega
    have hmain_mul : Ph * (2 + X) ≤ 2 ^ k * (2 + (A0 - h)) := by
      rw [h2k_pow]
      have hm := Nat.mul_le_mul_left Ph h3
      linarith
    have hlb_mono :
        2 ^ k * (2 + (A0 - h)) ≤
          2 ^ k * (2 + ∑ i : Fin k, (2 ^ (l i - 1) - 1)) := by
      rw [hsum_b]
      exact Nat.mul_le_mul_left (2 ^ k) (by omega)
    have hpos_Ph : 1 ≤ Ph := Nat.one_le_pow _ 2 (by decide)
    set Btot := ∑ i : Fin k, (2 ^ (l i - 1) - 1)
    have hstep1 : 1 + (2 ^ h - h - 1 + Ph * X) ≤ Ph * (2 + X) - 2 := by
      rw [h2h_pow] at hh_lt_pow ⊢
      have : Ph * (2 + X) = 2 * Ph + Ph * X := by ring
      omega
    have hstep2 : Ph * (2 + X) - 2 ≤ 2 ^ k * (2 + Btot) - 2 := by
      have := le_trans hmain_mul hlb_mono
      omega
    exact le_trans hstep1 hstep2

end FormalOeisA402716
