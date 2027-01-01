/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Exact bridge between the upstream bitmask-list definitions (`graphs`, `alternating`, `terms`, `a`
in `FormalConjectures/OEIS/402716.lean`) and `SimpleGraph (Fin n)` + `altSum` + `cliqueLeavesVal`:
  1. Bitmask bijection `ofMask n : Finset.range (2 ^ n) ↔ Finset (Fin n)` and borrow-free
     `testBit_sub_and : (s - (s &&& m)).testBit i = (s.testBit i && !m.testBit i)`;
  2. Decoding every `g ∈ graphsCode n` to a connected `SimpleGraph (Fin n)` satisfying
     `altCode g s = altSum (decodeGraph n g) (ofMask n s)` and
     `1 + termsCode n g = (univ.filter (fun S => altSum (decodeGraph n g) S ≠ 0)).card`;
  3. Encoding `K_k`-with-leaves (`1 ≤ k ≤ n`, `∑ i, l i = n - k`) into `graphsCode n` and
     evaluating its exact nonzero term count `cliqueLeavesVal k l`.
-/
module

public import FormalOeisA402716.DominatingStar

@[expose] public section

namespace FormalOeisA402716

open scoped Classical

/-- Mirror of `OeisA402716.graphs` for submodule compilation without importing `Challenge`. -/
def graphsCode : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (graphsCode n).flatMap fun g ↦
    ((List.range (2 ^ n)).filter fun m ↦ n == 0 || m != 0).map fun m ↦ (2 ^ n, m) :: g

/-- Mirror of `OeisA402716.alternating`. -/
def altCode : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 1
  | (b, m) :: g, s =>
    if s &&& b = 0 then altCode g s
    else altCode g s - altCode g (s - (s &&& m))

/-- Mirror of `OeisA402716.terms`. -/
def termsCode (n : ℕ) (g : List (ℕ × ℕ)) : ℕ :=
  ((List.range (2 ^ n)).filter fun s ↦ s != 0 && altCode g s != 0).length

/-- Mirror of `OeisA402716.a`. -/
def aCode (n : ℕ) : ℕ :=
  (graphsCode n).foldl (fun best g ↦ min best (termsCode n g)) (2 ^ n)

section BitmaskPrimitives

private lemma two_pow_pos' (i : ℕ) : 0 < 2 ^ i := Nat.pow_pos (by decide)

lemma testBit_eq_odd_div (x i : ℕ) : x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  by_cases h : (x / 2 ^ i) % 2 = 1
  · simp [h]
  · have h0 : (x / 2 ^ i) % 2 = 0 := by omega
    simp [h0]

lemma testBit_two_pow_eq (n i : ℕ) : (2 ^ n).testBit i = decide (i = n) := by
  rw [testBit_eq_odd_div]
  rcases lt_trichotomy i n with hlt | rfl | hgt
  · have hne : i ≠ n := ne_of_lt hlt
    obtain ⟨d, hd⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
    have hdiv : 2 ^ n / 2 ^ i = 2 * 2 ^ d := by
      rw [hd, pow_add, Nat.mul_div_right _ (two_pow_pos' i), pow_succ]
      ring
    simp [hne, hdiv]
  · simp [Nat.div_self (two_pow_pos' i)]
  · have hne : i ≠ n := ne_of_gt hgt
    have hlt_pow : 2 ^ n < 2 ^ i := (Nat.pow_lt_pow_iff_right (by decide)).2 hgt
    rw [Nat.div_eq_zero_iff_lt (two_pow_pos' i) |>.2 hlt_pow]
    simp [hne]

lemma and_two_pow_eq_zero_iff (s n : ℕ) : s &&& 2 ^ n = 0 ↔ s.testBit n = false := by
  constructor
  · intro h0
    have htb := congrArg (fun x : ℕ => x.testBit n) h0
    simp only [Nat.testBit_and, testBit_two_pow_eq, decide_true, Bool.and_true,
      Nat.zero_testBit] at htb
    exact htb
  · intro hfalse
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, testBit_two_pow_eq, Nat.zero_testBit]
    by_cases hin : i = n
    · subst hin; simp [hfalse]
    · simp [hin]

lemma and_div_two (s m : ℕ) : (s &&& m) / 2 = (s / 2) &&& (m / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two, Nat.testBit_and]

lemma and_mod_two (s m : ℕ) : (s &&& m) % 2 = if s % 2 = 1 ∧ m % 2 = 1 then 1 else 0 := by
  have h : (s &&& m) &&& 1 = (s &&& 1) &&& (m &&& 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases s.testBit i <;> cases m.testBit i <;> cases (1 : ℕ).testBit i <;> rfl
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.and_one_is_mod] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rw [hs, hm] <;> decide

lemma and_le_left (s m : ℕ) : s &&& m ≤ s := by
  induction s using Nat.strong_induction_on generalizing m with
  | ind s ih =>
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hdiv_lt : s / 2 < s := Nat.div_lt_self (by omega) (by decide)
      have h1 := ih (s / 2) hdiv_lt (m / 2)
      have h2 := and_div_two s m
      have h3 := and_mod_two s m
      have hs_decomp : s = 2 * (s / 2) + s % 2 := (Nat.div_add_mod s 2).symm
      have ha_decomp : s &&& m = 2 * ((s &&& m) / 2) + (s &&& m) % 2 :=
        (Nat.div_add_mod (s &&& m) 2).symm
      split_ifs at h3 <;> omega

/-- Borrow-free bitwise subtraction identity: `(s - (s &&& m)).testBit i = (s.testBit i && !m.testBit i)`. -/
lemma testBit_sub_and (s m i : ℕ) :
    (s - (s &&& m)).testBit i = (s.testBit i && !m.testBit i) := by
  induction i generalizing s m with
  | zero =>
    have h0 : ∀ x : ℕ, x.testBit 0 = decide (x % 2 = 1) := fun x => by
      rw [testBit_eq_odd_div]; simp
    rw [h0, h0, h0]
    have hle : s &&& m ≤ s := and_le_left s m
    have hmod := and_mod_two s m
    generalize s &&& m = a at hle hmod ⊢
    by_cases hs : s % 2 = 1 <;> by_cases hm : m % 2 = 1
    · simp only [hs, hm, and_self, ite_true] at hmod
      have hdiff : (s - a) % 2 = 0 := by omega
      simp [hs, hm, hdiff]
    · simp only [hs, hm, and_false, ite_false] at hmod
      have hdiff : (s - a) % 2 = 1 := by omega
      simp [hs, hm, hdiff]
    · simp only [hs, hm, false_and, ite_false] at hmod
      have hdiff : (s - a) % 2 = 0 := by omega
      simp [hs, hm, hdiff]
    · simp only [hs, hm, false_and, ite_false] at hmod
      have hdiff : (s - a) % 2 = 0 := by omega
      simp [hs, hm, hdiff]
  | succ i ih =>
    rw [← Nat.testBit_div_two, ← Nat.testBit_div_two s, ← Nat.testBit_div_two m]
    have hsub_div : (s - (s &&& m)) / 2 = s / 2 - ((s / 2) &&& (m / 2)) := by
      have hle_div : (s / 2) &&& (m / 2) ≤ s / 2 := and_le_left (s / 2) (m / 2)
      have hdiv := and_div_two s m
      have hmod := and_mod_two s m
      have hs_decomp : s = 2 * (s / 2) + s % 2 := (Nat.div_add_mod s 2).symm
      have ha_decomp : s &&& m = 2 * ((s &&& m) / 2) + (s &&& m) % 2 :=
        (Nat.div_add_mod (s &&& m) 2).symm
      split_ifs at hmod <;> omega
    rw [hsub_div]
    exact ih (s / 2) (m / 2)

lemma testBit_false_of_lt_two_pow {s i : ℕ} (hs : s < 2 ^ i) : s.testBit i = false := by
  rw [testBit_eq_odd_div]
  rw [Nat.div_eq_zero_iff_lt (two_pow_pos' i) |>.2 hs]
  simp

lemma exists_testBit_lt_of_ne_zero {m k : ℕ} (hlt : m < 2 ^ k) (hne : m ≠ 0) :
    ∃ i < k, m.testBit i = true := by
  by_contra hno
  push_neg at hno
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_cases hik : i < k
  · have h := hno i hik
    cases htb : m.testBit i
    · rfl
    · exact (h htb).elim
  · exact testBit_false_of_lt_two_pow
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

lemma testBit_add_two_pow_of_lt {a n i : ℕ} (ha : a < 2 ^ n) (hi : i < n) :
    (a + 2 ^ n).testBit i = a.testBit i := by
  have _ := ha
  rw [testBit_eq_odd_div, testBit_eq_odd_div]
  obtain ⟨d, hd⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ d) := by
    rw [hd, pow_add, pow_succ]; ring
  have hdiv : (a + 2 ^ n) / 2 ^ i = a / 2 ^ i + 2 * 2 ^ d := by
    rw [hpow, Nat.add_mul_div_left _ _ (two_pow_pos' i)]
  rw [hdiv]
  have hmod : (a / 2 ^ i + 2 * 2 ^ d) % 2 = (a / 2 ^ i) % 2 := by omega
  rw [hmod]

lemma testBit_add_two_pow_self_of_lt {a n : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit n = true := by
  rw [testBit_eq_odd_div]
  have hdiv : (a + 2 ^ n) / 2 ^ n = 1 := by
    have h1 : (a + 2 ^ n) / 2 ^ n = a / 2 ^ n + 1 :=
      Nat.add_div_right a (two_pow_pos' n)
    rw [h1, Nat.div_eq_zero_iff_lt (two_pow_pos' n) |>.2 ha]
  simp [hdiv]

/-- Subset of `Fin n` decoded from bitmask `s : ℕ`. -/
def ofMask (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => s.testBit i.val = true)

/-- Bitmask integer `∑_{i ∈ S} 2^i < 2^n` encoded from `S : Finset (Fin n)`. -/
def toMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

lemma toMask_lt_two_pow {n : ℕ} (S : Finset (Fin n)) : toMask S < 2 ^ n := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; simp [toMask]
  | succ n ih =>
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)
    have hsplit :
        toMask S = toMask S₀ + (if Fin.last n ∈ S then 2 ^ n else 0) := by
      unfold toMask
      have hS_eq :
          S = S₀.map Fin.castSuccEmb ∪ (if Fin.last n ∈ S then {Fin.last n} else ∅) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · by_cases hlast : Fin.last n ∈ S <;> simp [S₀, hlast]
        · intro i
          by_cases hlast : Fin.last n ∈ S <;> simp [S₀, hlast, Fin.castSucc_ne_last]
      conv_lhs => rw [hS_eq]
      rw [Finset.sum_union]
      · rw [Finset.sum_map]
        dsimp [Fin.castSuccEmb]
        by_cases hlast : Fin.last n ∈ S <;> simp [hlast]
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.1 hx₁ with ⟨i, _, rfl⟩
        by_cases hlast : Fin.last n ∈ S <;> simp [hlast, Fin.castSucc_ne_last] at hx₂
    rw [hsplit]
    have hlt₀ := ih S₀
    split_ifs <;> simp [pow_succ] <;> omega

lemma ofMask_toMask {n : ℕ} (S : Finset (Fin n)) : ofMask n (toMask S) = S := by
  induction n with
  | zero =>
    ext i; exact Fin.elim0 i
  | succ n ih =>
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)
    have hsplit :
        toMask S = toMask S₀ + (if Fin.last n ∈ S then 2 ^ n else 0) := by
      unfold toMask
      have hS_eq :
          S = S₀.map Fin.castSuccEmb ∪ (if Fin.last n ∈ S then {Fin.last n} else ∅) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · by_cases hlast : Fin.last n ∈ S <;> simp [S₀, hlast]
        · intro i
          by_cases hlast : Fin.last n ∈ S <;> simp [S₀, hlast, Fin.castSucc_ne_last]
      conv_lhs => rw [hS_eq]
      rw [Finset.sum_union]
      · rw [Finset.sum_map]
        dsimp [Fin.castSuccEmb]
        by_cases hlast : Fin.last n ∈ S <;> simp [hlast]
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.1 hx₁ with ⟨i, _, rfl⟩
        by_cases hlast : Fin.last n ∈ S <;> simp [hlast, Fin.castSucc_ne_last] at hx₂
    have hlt₀ : toMask S₀ < 2 ^ n := toMask_lt_two_pow S₀
    ext j
    simp only [ofMask, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Fin.lastCases ?_ ?_ j
    · rw [hsplit]
      by_cases hlast : Fin.last n ∈ S
      · simp [hlast, testBit_add_two_pow_self_of_lt hlt₀]
      · simp [hlast, testBit_false_of_lt_two_pow hlt₀]
    · intro i
      rw [hsplit]
      have hi_mem : i ∈ S₀ ↔ i.castSucc ∈ S := by simp [S₀]
      have hiff_ih : i ∈ S₀ ↔ (toMask S₀).testBit i.val = true := by
        conv_lhs => rw [← ih S₀]
        simp [ofMask]
      rw [← hi_mem, hiff_ih]
      by_cases hlast : Fin.last n ∈ S
      · simp only [if_pos hlast, Fin.val_castSucc]
        rw [testBit_add_two_pow_of_lt hlt₀ i.isLt]
      · simp [hlast]

lemma toMask_ofMask {n s : ℕ} (hs : s < 2 ^ n) : toMask (ofMask n s) = s := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = 0 := by simpa using hs
    subst hs0; simp [toMask, ofMask]
  | succ n ih =>
    by_cases hge : 2 ^ n ≤ s
    · set a := s - 2 ^ n
      have ha_lt : a < 2 ^ n := by rw [pow_succ] at hs; omega
      have hs_eq : s = a + 2 ^ n := by omega
      have hof :
          ofMask (n + 1) s =
            insert (Fin.last n) ((ofMask n a).map Fin.castSuccEmb) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [ofMask, hs_eq, testBit_add_two_pow_self_of_lt ha_lt]
        · intro i
          simp [ofMask, hs_eq, testBit_add_two_pow_of_lt ha_lt i.isLt, Fin.castSucc_ne_last]
      rw [hof]
      have hnot : Fin.last n ∉ (ofMask n a).map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      unfold toMask
      rw [Finset.sum_insert hnot, Finset.sum_map]
      dsimp [Fin.castSuccEmb]
      change 2 ^ n + toMask (ofMask n a) = s
      rw [ih ha_lt]
      omega
    · have hs_lt : s < 2 ^ n := by omega
      have hof : ofMask (n + 1) s = (ofMask n s).map Fin.castSuccEmb := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [ofMask, testBit_false_of_lt_two_pow hs_lt, Fin.castSucc_ne_last]
        · intro i
          simp [ofMask]
      rw [hof]
      unfold toMask
      rw [Finset.sum_map]
      dsimp [Fin.castSuccEmb]
      exact ih hs_lt

@[simp]
lemma ofMask_zero (n : ℕ) : ofMask n 0 = ∅ := by
  ext i; simp [ofMask]

end BitmaskPrimitives

section GraphDecoding

/-- Structural invariant characterizing lists `g ∈ graphsCode n`. -/
inductive ValidCode : ℕ → List (ℕ × ℕ) → Prop
  | nil : ValidCode 0 []
  | cons {n m : ℕ} {g : List (ℕ × ℕ)} :
      ValidCode n g → m < 2 ^ n → (n = 0 ∨ m ≠ 0) → ValidCode (n + 1) ((2 ^ n, m) :: g)

lemma mem_graphsCode_iff (n : ℕ) (g : List (ℕ × ℕ)) :
    g ∈ graphsCode n ↔ ValidCode n g := by
  induction n generalizing g with
  | zero =>
    simp only [graphsCode, List.mem_singleton]
    constructor
    · rintro rfl; exact ValidCode.nil
    · intro h; cases h; rfl
  | succ n ih =>
    simp only [graphsCode, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨g₀, hg₀, m, ⟨hm_lt, hm_cond⟩, rfl⟩
      refine ValidCode.cons ((ih g₀).1 hg₀) hm_lt ?_
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      · simp [hn0] at hm_cond
        exact Or.inr hm_cond
    · intro hv
      cases hv with
      | cons hv₀ hm_lt hm_cond =>
        refine ⟨_, (ih _).2 hv₀, _, ⟨hm_lt, ?_⟩, rfl⟩
        rcases hm_cond with rfl | hne
        · simp
        · simp [hne]

/-- Extract the earlier-neighbor bitmask for vertex `j : Fin n` from `g : List (ℕ × ℕ)`. -/
def maskAt : ∀ (n : ℕ), List (ℕ × ℕ) → Fin n → ℕ
  | 0, _, j => Fin.elim0 j
  | n + 1, [], _ => 0
  | n + 1, (_, m) :: g, j =>
    Fin.lastCases m (fun i => maskAt n g i) j

/-- Decode a list `g` on `n` vertices to its `SimpleGraph (Fin n)`. -/
def decodeGraph (n : ℕ) (g : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val < v.val ∧ (maskAt n g v).testBit u.val = true) ∨
    (v.val < u.val ∧ (maskAt n g u).testBit v.val = true)
  symm := ⟨by
    intro u v h
    rcases h with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

lemma decodeGraph_cons_castSucc (n m : ℕ) (g : List (ℕ × ℕ)) (i j : Fin n) :
    (decodeGraph (n + 1) ((2 ^ n, m) :: g)).Adj i.castSucc j.castSucc ↔
      (decodeGraph n g).Adj i j := by
  simp [decodeGraph, maskAt]

lemma decodeGraph_cons_last (n m : ℕ) (g : List (ℕ × ℕ)) (i : Fin n) :
    (decodeGraph (n + 1) ((2 ^ n, m) :: g)).Adj (Fin.last n) i.castSucc ↔
      m.testBit i.val = true := by
  simp only [decodeGraph, maskAt, Fin.val_last, Fin.val_castSucc, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  have hlt : i.val < n := i.isLt
  have hnlt : ¬ (n < i.val) := by omega
  simp [hlt, hnlt]

lemma altSum_map_castSucc (n m : ℕ) (g : List (ℕ × ℕ)) (S : Finset (Fin n)) :
    altSum (decodeGraph (n + 1) ((2 ^ n, m) :: g)) (S.map Fin.castSuccEmb) =
      altSum (decodeGraph n g) S := by
  classical
  unfold altSum
  set G₁ := decodeGraph (n + 1) ((2 ^ n, m) :: g)
  set G₀ := decodeGraph n g
  refine Finset.sum_bij (fun I _ => S.filter (fun i => i.castSucc ∈ I)) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    refine ⟨Finset.filter_subset _ S, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    intro hadj₀
    have hadj₁ : G₁.Adj a.castSucc b.castSucc :=
      (decodeGraph_cons_castSucc n m g a b).2 hadj₀
    exact hI.2 ha.2 hb.2 (fun hEq => hab (Fin.castSucc_inj.1 hEq)) hadj₁
  · intro I₁ h₁ I₂ h₂ hEq
    simp only [Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
    ext x
    constructor
    · intro hx₁
      rcases Finset.mem_map.1 (h₁.1 hx₁) with ⟨i, hiS, rfl⟩
      have hi_in : i ∈ S.filter (fun j => j.castSucc ∈ I₂) := by
        rw [← hEq]; exact Finset.mem_filter.2 ⟨hiS, hx₁⟩
      exact (Finset.mem_filter.1 hi_in).2
    · intro hx₂
      rcases Finset.mem_map.1 (h₂.1 hx₂) with ⟨i, hiS, rfl⟩
      have hi_in : i ∈ S.filter (fun j => j.castSucc ∈ I₁) := by
        rw [hEq]; exact Finset.mem_filter.2 ⟨hiS, hx₂⟩
      exact (Finset.mem_filter.1 hi_in).2
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    refine ⟨J.map Fin.castSuccEmb, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.map_subset_map.2 hJ.1, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_map.1 ha with ⟨i, hiJ, rfl⟩
      rcases Finset.mem_map.1 hb with ⟨j, hjJ, rfl⟩
      intro hadj₁
      have hadj₀ : G₀.Adj i j := (decodeGraph_cons_castSucc n m g i j).1 hadj₁
      exact hJ.2 hiJ hjJ (fun hEq => hab (hEq ▸ rfl)) hadj₀
    · ext i
      simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
        exists_eq_right]
      exact ⟨fun h => h.2, fun h => ⟨hJ.1 h, h⟩⟩
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_powerset] at hI
    have hmap : (S.filter (fun i => i.castSucc ∈ I)).map Fin.castSuccEmb = I := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨i, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hx
        rcases Finset.mem_map.1 (hI.1 hx) with ⟨i, hiS, rfl⟩
        exact ⟨i, ⟨hiS, hx⟩, rfl⟩
    have hc : (S.filter (fun i => i.castSucc ∈ I)).card = I.card := by
      rw [← Finset.card_map Fin.castSuccEmb, hmap]
    rw [hc]

/-- **Exact Recurrence Bridge:**
For every valid `g` on `n` vertices and every `s : ℕ`,
`altCode g s = altSum (decodeGraph n g) (ofMask n s)`. -/
lemma altCode_eq_altSum {n : ℕ} {g : List (ℕ × ℕ)} (hg : ValidCode n g) (s : ℕ) :
    altCode g s = altSum (decodeGraph n g) (ofMask n s) := by
  classical
  induction hg generalizing s with
  | nil =>
    have h0 : ofMask 0 s = ∅ := Finset.eq_empty_of_isEmpty _
    rw [h0]
    simp [altCode]
  | @cons n m g₀ hg₀ _ _ ih =>
    simp only [altCode]
    by_cases hbit : s &&& 2 ^ n = 0
    · rw [if_pos hbit]
      have htb_n : s.testBit n = false := (and_two_pow_eq_zero_iff s n).1 hbit
      have hof : ofMask (n + 1) s = (ofMask n s).map Fin.castSuccEmb := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [ofMask, htb_n, Fin.castSucc_ne_last]
        · intro i; simp [ofMask]
      rw [hof, altSum_map_castSucc, ih s]
    · rw [if_neg hbit]
      have htb_n : s.testBit n = true := by
        cases h : s.testBit n
        · exact (hbit ((and_two_pow_eq_zero_iff s n).2 h)).elim
        · rfl
      have hlast_mem : Fin.last n ∈ ofMask (n + 1) s := by
        simp [ofMask, htb_n]
      rw [altSum_erase_sub (decodeGraph (n + 1) ((2 ^ n, m) :: g₀)) (ofMask (n + 1) s) hlast_mem]
      have herase :
          (ofMask (n + 1) s).erase (Fin.last n) = (ofMask n s).map Fin.castSuccEmb := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.castSucc_ne_last]
        · intro i; simp [ofMask, Fin.castSucc_ne_last]
      have hfilt :
          ((ofMask (n + 1) s).erase (Fin.last n)).filter
              (fun u => ¬ (decodeGraph (n + 1) ((2 ^ n, m) :: g₀)).Adj (Fin.last n) u) =
            (ofMask n (s - (s &&& m))).map Fin.castSuccEmb := by
        rw [herase]
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.castSucc_ne_last]
        · intro i
          simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
            exists_eq_right, ofMask, Finset.mem_univ, true_and, decodeGraph_cons_last,
            testBit_sub_and, Bool.and_eq_true, Bool.not_eq_true']
          cases hm_tb : m.testBit i.val <;> simp
      rw [hfilt, herase, altSum_map_castSucc, altSum_map_castSucc, ih s, ih (s - (s &&& m))]

/-- Every valid code `g ∈ graphsCode n` (`1 ≤ n`) decodes to a connected `SimpleGraph (Fin n)`. -/
lemma decodeGraph_connected {n : ℕ} (hn : 1 ≤ n) {g : List (ℕ × ℕ)} (hg : ValidCode n g) :
    (decodeGraph n g).Connected := by
  have hmask : ∀ j : Fin n, maskAt n g j < 2 ^ j.val ∧ (0 < j.val → maskAt n g j ≠ 0) := by
    clear hn
    induction hg with
    | nil => intro j; exact Fin.elim0 j
    | @cons k m g₀ _ hm_lt hm_cond ih =>
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [maskAt, Fin.val_last, Fin.lastCases_last]
        refine ⟨hm_lt, fun hpos => ?_⟩
        rcases hm_cond with rfl | hne
        · omega
        · exact hne
      · intro i
        simpa [maskAt] using ih i
  refine (decodeGraph n g).connected_iff_exists_forall_reachable.2 ⟨⟨0, by omega⟩, fun j => ?_⟩
  suffices hval : ∀ (t : ℕ) (ht : t < n), (decodeGraph n g).Reachable ⟨0, by omega⟩ ⟨t, ht⟩ by
    exact hval j.val j.isLt
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases ht0 : t = 0
    · subst ht0; exact SimpleGraph.Reachable.refl _
    · have hpos : 0 < t := by omega
      have ⟨hlt_m, hne_m⟩ := hmask ⟨t, ht⟩
      dsimp at hlt_m hne_m
      obtain ⟨u, hut, htb⟩ := exists_testBit_lt_of_ne_zero hlt_m (hne_m hpos)
      have hu_lt_n : u < n := lt_trans hut ht
      have hadj : (decodeGraph n g).Adj ⟨u, hu_lt_n⟩ ⟨t, ht⟩ := Or.inl ⟨hut, htb⟩
      exact (ih u hut hu_lt_n).trans hadj.reachable

/-- Exact term-count bridge: for every `g ∈ graphsCode n`,
`1 + termsCode n g = (univ.filter (fun S : Finset (Fin n) => altSum (decodeGraph n g) S ≠ 0)).card`. -/
lemma one_add_termsCode_eq_card_nz {n : ℕ} {g : List (ℕ × ℕ)} (hg : ValidCode n g) :
    1 + termsCode n g =
      (Finset.univ.filter (fun S : Finset (Fin n) => altSum (decodeGraph n g) S ≠ 0)).card := by
  classical
  set G := decodeGraph n g
  unfold termsCode
  -- Convert List.length ((List.range (2^n)).filter ...) to Finset.card ((Finset.range (2^n)).filter ...)
  have hlist :
      ((List.range (2 ^ n)).filter (fun s => s != 0 && altCode g s != 0)).length =
        ((Finset.range (2 ^ n)).filter (fun s => s ≠ 0 ∧ altCode g s ≠ 0)).card := by
    have haux : ∀ (m : ℕ) (p : ℕ → Bool),
        ((List.range m).filter p).length =
          ((Finset.range m).filter (fun s => p s = true)).card := by
      intro m p
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
          Finset.filter_insert]
        by_cases hp : p m = true
        · have hnot : m ∉ (Finset.range m).filter (fun s => p s = true) := by simp
          simp [hp, Finset.card_insert_of_notMem hnot]
        · have hpf : p m = false := by cases h : p m <;> simp_all
          simp [hpf]
    rw [haux (2 ^ n) (fun s => s != 0 && altCode g s != 0)]
    apply congrArg Finset.card
    ext s
    simp
  rw [hlist]
  -- Biject (Finset.range (2^n)).filter (s ≠ 0 ∧ altCode g s ≠ 0) with (univ.erase ∅).filter (altSum G S ≠ 0)
  have hbij :
      ((Finset.range (2 ^ n)).filter (fun s => s ≠ 0 ∧ altCode g s ≠ 0)).card =
        ((Finset.univ.filter (fun S : Finset (Fin n) => altSum G S ≠ 0)).erase ∅).card := by
    refine Finset.card_bij (fun s _ => ofMask n s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      rcases hs with ⟨hs_lt, hs_ne0, hnz⟩
      rw [altCode_eq_altSum hg s] at hnz
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz⟩⟩
      intro hempty
      apply hs_ne0
      have := congrArg toMask hempty
      rw [toMask_ofMask hs_lt] at this
      simpa [toMask] using this
    · intro s₁ h₁ s₂ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂
      have := congrArg toMask hEq
      rwa [toMask_ofMask h₁.1, toMask_ofMask h₂.1] at this
    · intro S hS
      rcases Finset.mem_erase.1 hS with ⟨hSne, hSf⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSf
      refine ⟨toMask S, ?_, ofMask_toMask S⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨toMask_lt_two_pow S, ?_, ?_⟩
      · intro h0
        apply hSne
        rw [← ofMask_toMask S, h0, ofMask_zero]
      · rw [altCode_eq_altSum hg (toMask S), ofMask_toMask S]
        exact hSf
  rw [hbij]
  have hempty_in : (∅ : Finset (Fin n)) ∈ Finset.univ.filter (fun S : Finset (Fin n) => altSum G S ≠ 0) := by
    simp
  rw [Finset.card_erase_of_mem hempty_in]
  have hpos : 1 ≤ (Finset.univ.filter (fun S : Finset (Fin n) => altSum G S ≠ 0)).card :=
    Finset.card_pos.2 ⟨∅, hempty_in⟩
  omega

end GraphDecoding

section CliqueWithLeavesEncoding

/-- Given an arbitrary ordering `f : ℕ → ℕ` where `f 0 = 0` and for `j > 0`,
`0 < f j < 2 ^ j`, build the corresponding `g ∈ graphsCode n` recursively! -/
def buildCodeFromMasks (f : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => (2 ^ j, f j) :: buildCodeFromMasks f j

lemma validCode_buildCodeFromMasks (f : ℕ → ℕ) (n : ℕ)
    (hf_lt : ∀ j < n, f j < 2 ^ j)
    (hf_ne : ∀ j < n, 0 < j → f j ≠ 0) :
    ValidCode n (buildCodeFromMasks f n) := by
  induction n with
  | zero => exact ValidCode.nil
  | succ n ih =>
    refine ValidCode.cons
      (ih (fun j hj => hf_lt j (by omega)) (fun j hj => hf_ne j (by omega)))
      (hf_lt n (by omega)) ?_
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · exact Or.inr (hf_ne n (by omega) (by omega))

lemma maskAt_buildCodeFromMasks (f : ℕ → ℕ) (n : ℕ) (j : Fin n) :
    maskAt n (buildCodeFromMasks f n) j = f j.val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ j
    · simp [buildCodeFromMasks, maskAt]
    · intro i
      simpa [buildCodeFromMasks, maskAt] using ih i

lemma testBit_two_pow_sub_one (j i : ℕ) : (2 ^ j - 1).testBit i = decide (i < j) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    cases i with
    | zero =>
      rw [testBit_eq_odd_div]
      simp only [pow_zero, Nat.div_one, Nat.zero_lt_succ, decide_true, decide_eq_true_eq]
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have h1 : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
        rw [pow_succ]; omega
      omega
    | succ i =>
      rw [← Nat.testBit_div_two]
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have hdiv : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by
        rw [pow_succ]; omega
      rw [hdiv, ih i]
      simp

/-- Construct an explicit `g ∈ graphsCode n` realizing `K_k` with `l i` leaves on center `i`,
and prove `termsCode n g = cliqueLeavesVal k l`. -/
lemma exists_graphsCode_with_terms_eq_cliqueLeavesVal
    (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (l : Fin k → ℕ)
    (hsum : (∑ i : Fin k, l i) = n - k) :
    ∃ g ∈ graphsCode n, termsCode n g = cliqueLeavesVal k l := by
  classical
  -- Biject leaf indices `Fin (n - k)` with `Σ i : Fin k, Fin (l i)`
  have hcard_sig : Fintype.card (Σ i : Fin k, Fin (l i)) = n - k := by
    simp [hsum]
  let eL : Fin (n - k) ≃ (Σ i : Fin k, Fin (l i)) :=
    (Fintype.equivFinOfCardEq hcard_sig).symm
  let f : ℕ → ℕ := fun j =>
    if hj : j < k then 2 ^ j - 1
    else if hjn : j < n then 2 ^ (eL ⟨j - k, by omega⟩).1.val
    else 0
  have hf_lt : ∀ j < n, f j < 2 ^ j := by
    intro j hjn
    dsimp [f]
    by_cases hjk : j < k
    · simp only [dif_pos hjk]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      omega
    · simp only [dif_neg hjk, dif_pos hjn]
      have hlt_c : (eL ⟨j - k, by omega⟩).1.val < j :=
        lt_of_lt_of_le (eL ⟨j - k, by omega⟩).1.isLt (by omega)
      exact (Nat.pow_lt_pow_iff_right (by decide)).2 hlt_c
  have hf_ne : ∀ j < n, 0 < j → f j ≠ 0 := by
    intro j hjn hj0
    dsimp [f]
    by_cases hjk : j < k
    · simp only [dif_pos hjk]
      have : 2 ≤ 2 ^ j := by
        calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj0
      omega
    · simp only [dif_neg hjk, dif_pos hjn]
      exact pow_ne_zero _ (by decide)
  set g := buildCodeFromMasks f n
  have hg_valid : ValidCode n g := validCode_buildCodeFromMasks f n hf_lt hf_ne
  refine ⟨g, (mem_graphsCode_iff n g).2 hg_valid, ?_⟩
  -- Suffices to show NZ.card = 1 + cliqueLeavesVal k l!
  set G := decodeGraph n g
  have hbridge : 1 + termsCode n g =
      (Finset.univ.filter (fun S : Finset (Fin n) => altSum G S ≠ 0)).card :=
    one_add_termsCode_eq_card_nz hg_valid
  suffices hcard_NZ :
      (Finset.univ.filter (fun S : Finset (Fin n) => altSum G S ≠ 0)).card =
        1 + cliqueLeavesVal k l by
    rw [hcard_NZ] at hbridge
    omega
  -- Characterize adjacency of G = decodeGraph n g cleanly!
  let centerEmb : Fin k ↪ Fin n :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  have hcenter_val : ∀ i : Fin k, (centerEmb i).val = i.val := fun _ => rfl
  let leafEmb : (Σ i : Fin k, Fin (l i)) ↪ Fin n :=
    ⟨fun p => ⟨k + (eL.symm p).val, by have := (eL.symm p).isLt; omega⟩,
     fun a b h => by
       have h1 : k + (eL.symm a).val = k + (eL.symm b).val := Fin.mk.inj h
       have h2 : eL.symm a = eL.symm b := Fin.ext (by omega)
       exact eL.symm.injective h2⟩
  have hleaf_val : ∀ p : (Σ i : Fin k, Fin (l i)), (leafEmb p).val = k + (eL.symm p).val :=
    fun _ => rfl
  let leafOf : ∀ (i : Fin k), Fin (l i) ↪ Fin n := fun i =>
    ⟨fun t => leafEmb ⟨i, t⟩, fun t₁ t₂ h => (Sigma.mk.inj_iff.1 (leafEmb.injective h)).2.eq⟩
  have hleafOf_eq : ∀ (i : Fin k) (t : Fin (l i)), leafOf i t = leafEmb ⟨i, t⟩ :=
    fun _ _ => rfl
  let Centers : Finset (Fin n) := Finset.univ.map centerEmb
  let Leaves : Fin k → Finset (Fin n) := fun i =>
    (Finset.univ : Finset (Fin (l i))).map (leafOf i)
  have hCenters_card : Centers.card = k := by simp [Centers]
  have hLeaves_card : ∀ i : Fin k, (Leaves i).card = l i := fun i => by simp [Leaves]
  have hC_disj_L : ∀ i : Fin k, Disjoint Centers (Leaves i) := by
    intro i
    rw [Finset.disjoint_left]
    intro v hvC hvL
    rcases Finset.mem_map.1 hvC with ⟨c, _, rfl⟩
    rcases Finset.mem_map.1 hvL with ⟨t, _, hEq⟩
    rw [hleafOf_eq] at hEq
    have hval_eq : (leafEmb ⟨i, t⟩).val = (centerEmb c).val := congrArg Fin.val hEq
    rw [hleaf_val, hcenter_val] at hval_eq
    have := c.isLt
    omega
  have hL_disj : ∀ i j : Fin k, i ≠ j → Disjoint (Leaves i) (Leaves j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_map.1 hvi with ⟨t₁, _, rfl⟩
    rcases Finset.mem_map.1 hvj with ⟨t₂, _, hEq⟩
    rw [hleafOf_eq, hleafOf_eq] at hEq
    have hsig := leafEmb.injective hEq.symm
    exact hij (congrArg Sigma.fst hsig)
  have hPart_univ : ∀ v : Fin n, v ∈ Centers ∨ ∃ i : Fin k, v ∈ Leaves i := by
    intro v
    by_cases hvk : v.val < k
    · exact Or.inl (Finset.mem_map.2 ⟨⟨v.val, hvk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · right
      let idx : Fin (n - k) := ⟨v.val - k, by omega⟩
      let p := eL idx
      refine ⟨p.1, Finset.mem_map.2 ⟨p.2, Finset.mem_univ _, ?_⟩⟩
      apply Fin.ext
      rw [hleafOf_eq, Sigma.eta, hleaf_val]
      have : eL.symm p = idx := eL.symm_apply_apply idx
      rw [this]
      dsimp [idx]
      omega
  -- Exact adjacency laws of G:
  have hadj_CC : ∀ a b : Fin k, a ≠ b → G.Adj (centerEmb a) (centerEmb b) := by
    intro a b hab
    dsimp [G, decodeGraph]
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · left
      rw [hcenter_val, hcenter_val]
      refine ⟨hlt, ?_⟩
      rw [maskAt_buildCodeFromMasks, hcenter_val]
      dsimp [f]
      rw [dif_pos b.isLt, testBit_two_pow_sub_one]
      simp [hlt]
    · right
      rw [hcenter_val, hcenter_val]
      refine ⟨hgt, ?_⟩
      rw [maskAt_buildCodeFromMasks, hcenter_val]
      dsimp [f]
      rw [dif_pos a.isLt, testBit_two_pow_sub_one]
      simp [hgt]
  have hadj_leaf_iff : ∀ (i : Fin k) (v : Fin n), v ∈ Leaves i →
      ∀ u : Fin n, G.Adj v u ↔ u = centerEmb i := by
    intro i v hvL u
    rcases Finset.mem_map.1 hvL with ⟨t, _, rfl⟩
    rw [hleafOf_eq]
    dsimp [G, decodeGraph]
    have hv_ge : k ≤ (leafEmb ⟨i, t⟩).val := by rw [hleaf_val]; omega
    have hmask_v : maskAt n g (leafEmb ⟨i, t⟩) = 2 ^ i.val := by
      rw [maskAt_buildCodeFromMasks, hleaf_val]
      dsimp [f]
      have hnk : ¬ (k + (eL.symm ⟨i, t⟩).val < k) := by omega
      have hlt_n : k + (eL.symm ⟨i, t⟩).val < n := by
        rw [← hleaf_val]; exact (leafEmb ⟨i, t⟩).isLt
      rw [dif_neg hnk, dif_pos hlt_n]
      have hsub : (⟨k + (eL.symm ⟨i, t⟩).val - k, by omega⟩ : Fin (n - k)) = eL.symm ⟨i, t⟩ := by
        ext; dsimp; omega
      rw [hsub, eL.apply_symm_apply]
    constructor
    · rintro (⟨hvu, htb_u⟩ | ⟨huv, htb_v⟩)
      · -- Impossible: u.val > v.val ≥ k, so maskAt n g u = 2 ^ owner_u < 2 ^ k ≤ 2 ^ v.val!
        rw [maskAt_buildCodeFromMasks] at htb_u
        have huk : ¬ (u.val < k) := by omega
        dsimp [f] at htb_u
        rw [dif_neg huk, dif_pos u.isLt, testBit_two_pow_eq, decide_eq_true_eq] at htb_u
        have := (eL ⟨u.val - k, by omega⟩).1.isLt
        omega
      · rw [hmask_v, testBit_two_pow_eq, decide_eq_true_eq] at htb_v
        apply Fin.ext
        rw [hcenter_val]
        exact htb_v
    · rintro rfl
      right
      rw [hcenter_val]
      refine ⟨lt_of_lt_of_le i.isLt hv_ge, ?_⟩
      rw [hmask_v, testBit_two_pow_eq]
      simp
  -- Key leaf-cancellation lemma:
  -- If (S ∩ Leaves i).Nonempty, then:
  --   (a) if centerEmb i ∉ S, altSum G S = 0;
  --   (b) any independent set I ⊆ S contributing after pairing on (S ∩ Leaves i) must contain centerEmb i!
  -- Even simpler: prove directly by induction on |S ∩ Leaves i| using altSum_erase_sub!
  have hLeaf_reduce : ∀ (i : Fin k) (S : Finset (Fin n)),
      (S ∩ Leaves i).Nonempty →
      altSum G S =
        if centerEmb i ∈ S then - altSum G (S.filter (fun u => u ∉ Insert.insert (centerEmb i) (Leaves i) ∧ ¬ G.Adj (centerEmb i) u))
        else 0 := by
    -- Wait: let`s prove the exact one-line cancellation directly on S.powerset!
    intro i S hSL_ne
    unfold altSum
    set SL := S ∩ Leaves i
    set SR := S \ SL
    by_cases hci : centerEmb i ∈ S
    · rw [if_pos hci]
      -- Split independent I ⊆ S by centerEmb i ∉ I vs centerEmb i ∈ I:
      -- 1) When centerEmb i ∉ I: for EVERY I₀ ⊆ SR \ {centerEmb i} independent,
      --    I₀ has NO neighbors in SL (since centerEmb i is the unique neighbor of SL!),
      --    so I₀ ∪ U is independent for EVERY U ⊆ SL, summing to (-1)^|I₀| * ∑_{U ⊆ SL} (-1)^|U| = 0!
      set IndS := S.powerset.filter (fun I : Finset (Fin n) => G.IsIndepSet (I : Set (Fin n)))
      have hsplit_ci :
          (∑ I ∈ IndS, (-1 : ℤ) ^ I.card) =
            (∑ I ∈ IndS.filter (fun I => centerEmb i ∉ I), (-1 : ℤ) ^ I.card) +
              (∑ I ∈ IndS.filter (fun I => centerEmb i ∈ I), (-1 : ℤ) ^ I.card) := by
        rw [← Finset.sum_filter_add_sum_filter_not IndS
          (fun I : Finset (Fin n) => centerEmb i ∈ I) (fun I => (-1 : ℤ) ^ I.card), add_comm]
      rw [hsplit_ci]
      -- First sum vanishes by pairing on w₀ ∈ SL!
      obtain ⟨w₀, hw₀SL⟩ := hSL_ne
      have hw₀S : w₀ ∈ S := (Finset.mem_inter.1 hw₀SL).1
      have hw₀L : w₀ ∈ Leaves i := (Finset.mem_inter.1 hw₀SL).2
      have hzero_no_ci :
          (∑ I ∈ IndS.filter (fun I => centerEmb i ∉ I), (-1 : ℤ) ^ I.card) = 0 := by
        set A0 := (IndS.filter (fun I => centerEmb i ∉ I)).filter (fun I => w₀ ∉ I)
        set A1 := (IndS.filter (fun I => centerEmb i ∉ I)).filter (fun I => w₀ ∈ I)
        have hsp :
            (∑ I ∈ IndS.filter (fun I => centerEmb i ∉ I), (-1 : ℤ) ^ I.card) =
              (∑ I ∈ A0, (-1 : ℤ) ^ I.card) + (∑ I ∈ A1, (-1 : ℤ) ^ I.card) := by
          dsimp only [A0, A1]
          rw [← Finset.sum_filter_add_sum_filter_not
            (IndS.filter (fun I => centerEmb i ∉ I)) (fun I => w₀ ∈ I)
            (fun I => (-1 : ℤ) ^ I.card), add_comm]
        rw [hsp]
        have hbij_w :
            (∑ I ∈ A1, (-1 : ℤ) ^ I.card) = - (∑ J ∈ A0, (-1 : ℤ) ^ J.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun I _ => I.erase w₀) ?_ ?_ ?_ ?_
          · intro I hI
            simp only [A1, A0, IndS, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
            refine ⟨⟨⟨(Finset.erase_subset w₀ I).trans hI.1.1.1,
              hI.1.1.2.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)⟩,
              fun hci_er => hI.1.2 (Finset.mem_of_mem_erase hci_er)⟩, Finset.notMem_erase w₀ I⟩
          · intro I₁ h₁ I₂ h₂ hEq
            simp only [A1, Finset.mem_filter] at h₁ h₂
            rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hEq]
          · intro J hJ
            simp only [A0, A1, IndS, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
            have hw₀_ne_ci : w₀ ≠ centerEmb i := fun hEq =>
              Finset.disjoint_left.1 (hC_disj_L i) (hEq ▸ Finset.mem_map_of_mem centerEmb (Finset.mem_univ i)) hw₀L
            refine ⟨insert w₀ J, ⟨⟨⟨Finset.insert_subset_iff.2 ⟨hw₀S, hJ.1.1.1⟩, ?_⟩, ?_⟩,
              Finset.mem_insert_self w₀ J⟩, Finset.erase_insert hJ.2⟩
            · intro a ha b hb hab
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
              rcases ha with ha_eq | haJ
              · rcases hb with hb_eq | hbJ
                · exact (hab (ha_eq.trans hb_eq.symm)).elim
                · intro hadj
                  rw [ha_eq] at hadj
                  exact hJ.1.2 (((hadj_leaf_iff i w₀ hw₀L b).1 hadj) ▸ hbJ)
              · rcases hb with hb_eq | hbJ
                · intro hadj
                  rw [hb_eq] at hadj
                  exact hJ.1.2 (((hadj_leaf_iff i w₀ hw₀L a).1 hadj.symm) ▸ haJ)
                · exact hJ.1.1.2 haJ hbJ hab
            · intro hci_in
              rcases Finset.mem_insert.1 hci_in with hEq | hciJ
              · exact hw₀_ne_ci hEq.symm
              · exact hJ.1.2 hciJ
          · intro I hI
            simp only [A1, Finset.mem_filter] at hI
            have hc : I.card = (I.erase w₀).card + 1 := by
              have := Finset.card_pos.2 ⟨w₀, hI.2⟩
              rw [Finset.card_erase_of_mem hI.2]
              omega
            rw [hc, pow_succ]; ring
        rw [hbij_w]; ring
      rw [hzero_no_ci, zero_add]
      -- Second sum (centerEmb i ∈ I): bijects I ↦ I.erase (centerEmb i) onto T.powerset.filter IsIndepSet!
      set T := S.filter (fun u => u ∉ Insert.insert (centerEmb i) (Leaves i) ∧ ¬ G.Adj (centerEmb i) u)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun I _ => I.erase (centerEmb i)) ?_ ?_ ?_ ?_
      · intro I hI
        simp only [IndS, T, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
        refine ⟨fun u hu => ?_, hI.1.2.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)⟩
        rcases Finset.mem_erase.1 hu with ⟨hu_ne, huI⟩
        have hnadj : ¬ G.Adj (centerEmb i) u :=
          hI.1.2 hI.2 huI hu_ne.symm
        refine Finset.mem_filter.2 ⟨hI.1.1 huI, ⟨?_, hnadj⟩⟩
        intro hu_bad
        rcases Finset.mem_insert.1 hu_bad with hEq | huL
        · exact hu_ne hEq
        · exact hnadj (((hadj_leaf_iff i u huL (centerEmb i)).2 rfl).symm)
      · intro I₁ h₁ I₂ h₂ hEq
        simp only [IndS, Finset.mem_filter] at h₁ h₂
        rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hEq]
      · intro J hJ
        simp only [T, IndS, Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
        have hci_notJ : centerEmb i ∉ J := fun h =>
          (Finset.mem_filter.1 (hJ.1 h)).2.1 (Finset.mem_insert_self _ _)
        refine ⟨insert (centerEmb i) J, ⟨⟨Finset.insert_subset_iff.2
          ⟨hci, fun u hu => (Finset.mem_filter.1 (hJ.1 hu)).1⟩, ?_⟩,
          Finset.mem_insert_self _ J⟩, Finset.erase_insert hci_notJ⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haJ
        · rcases hb with rfl | hbJ
          · exact (hab rfl).elim
          · exact (Finset.mem_filter.1 (hJ.1 hbJ)).2.2
        · rcases hb with rfl | hbJ
          · exact fun hadj => (Finset.mem_filter.1 (hJ.1 haJ)).2.2 hadj.symm
          · exact hJ.2 haJ hbJ hab
      · intro I hI
        simp only [IndS, Finset.mem_filter] at hI
        have hc : I.card = (I.erase (centerEmb i)).card + 1 := by
          have := Finset.card_pos.2 ⟨centerEmb i, hI.2⟩
          rw [Finset.card_erase_of_mem hI.2]
          omega
        rw [hc, pow_succ]; ring
    · -- centerEmb i ∉ S: w₀ ∈ SL is completely isolated in S, so pairing w₀ ∈ I vs w₀ ∉ I gives 0!
      rw [if_neg hci]
      obtain ⟨w₀, hw₀SL⟩ := hSL_ne
      have hw₀S : w₀ ∈ S := (Finset.mem_inter.1 hw₀SL).1
      have hw₀L : w₀ ∈ Leaves i := (Finset.mem_inter.1 hw₀SL).2
      change altSum G S = 0
      rw [altSum_erase_sub G S hw₀S]
      have hfilt_iso : ((S.erase w₀).filter (fun u => ¬ G.Adj w₀ u)) = S.erase w₀ := by
        ext u
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hu hadj
        have hu_eq : u = centerEmb i := (hadj_leaf_iff i w₀ hw₀L u).1 hadj
        exact hci (hu_eq ▸ Finset.mem_of_mem_erase hu)
      rw [hfilt_iso, sub_self]
  -- Now characterize {S : altSum G S ≠ 0} completely!
  -- Let leafOcc S := univ.filter (fun i : Fin k => (S ∩ Leaves i).Nonempty)
  let leafOcc : Finset (Fin n) → Finset (Fin k) := fun S =>
    Finset.univ.filter (fun i : Fin k => (S ∩ Leaves i).Nonempty)
  set NZ := Finset.univ.filter (fun S : Finset (Fin n) => altSum G S ≠ 0)
  -- Show no S ∈ NZ has 2 ≤ (leafOcc S).card!
  have hno_two_leaves : ∀ S ∈ NZ, (leafOcc S).card ≤ 1 := by
    intro S hS
    by_contra hgt
    have h2 : 1 < (leafOcc S).card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
    simp only [leafOcc, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    apply hS
    rw [hLeaf_reduce i S hi]
    split_ifs with hci
    · set T := S.filter (fun u => u ∉ Insert.insert (centerEmb i) (Leaves i) ∧ ¬ G.Adj (centerEmb i) u)
      -- Notice S ∩ Leaves j ⊆ T (since Leaves j is disjoint from {centerEmb i} ∪ Leaves i, and not adjacent to centerEmb i!),
      -- while centerEmb j ∉ T (since G.Adj (centerEmb i) (centerEmb j))!
      have hTj_ne : (T ∩ Leaves j).Nonempty := by
        obtain ⟨w, hw⟩ := hj
        rcases Finset.mem_inter.1 hw with ⟨hwS, hwLj⟩
        refine ⟨w, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hwS, ?_, ?_⟩, hwLj⟩⟩
        · change w ∉ insert (centerEmb i) (Leaves i)
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun hEq => Finset.disjoint_left.1 (hC_disj_L j)
            (hEq ▸ Finset.mem_map_of_mem centerEmb (Finset.mem_univ i)) hwLj,
            fun hLi => Finset.disjoint_left.1 (hL_disj i j hij) hLi hwLj⟩
        · intro hadj
          have hEq := (hadj_leaf_iff j w hwLj (centerEmb i)).1 hadj.symm
          exact hij (centerEmb.injective hEq)
      have hcj_notT : centerEmb j ∉ T := by
        intro hmem
        exact (Finset.mem_filter.1 hmem).2.2 (hadj_CC i j hij)
      rw [hLeaf_reduce j T hTj_ne, if_neg hcj_notT, neg_zero]
    · rfl
  -- Partition NZ into (leafOcc S).card = 0 and (leafOcc S).card = 1!
  set NZ_clq := NZ.filter (fun S => (leafOcc S).card = 0)
  set NZ_one := NZ.filter (fun S => (leafOcc S).card = 1)
  have hNZ_union : NZ = NZ_clq ∪ NZ_one := by
    ext S
    simp only [NZ_clq, NZ_one, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hS
      have hle := hno_two_leaves S hS
      by_cases h0 : (leafOcc S).card = 0
      · exact Or.inl ⟨hS, h0⟩
      · exact Or.inr ⟨hS, by omega⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hNZ_disj : Disjoint NZ_clq NZ_one := by
    rw [Finset.disjoint_left]; intro S h0 h1
    simp only [NZ_clq, NZ_one, Finset.mem_filter] at h0 h1; omega
  -- Count NZ_clq: exactly {S ⊆ Centers : S.card ≠ 1}, cardinality 2^k - k!
  have hNZ_clq_card : NZ_clq.card = 2 ^ k - k := by
    set TargetClq := (Finset.univ : Finset (Finset (Fin k))).filter (fun I => I.card ≠ 1)
    have hTargetClq_card : TargetClq.card = 2 ^ k - k := by
      have hsp : TargetClq.card +
          ((Finset.univ : Finset (Finset (Fin k))).filter (fun I => ¬ (I.card ≠ 1))).card =
          (Finset.univ : Finset (Finset (Fin k))).card :=
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Finset (Fin k)))) (fun I => I.card ≠ 1)
      have hsing :
          ((Finset.univ : Finset (Finset (Fin k))).filter (fun I => ¬ (I.card ≠ 1))).card = k := by
        have hk_im : ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))).card = k := by
          rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
            Finset.card_univ, Fintype.card_fin]
        have hset_eq :
            (Finset.univ : Finset (Finset (Fin k))).filter (fun I => ¬ (I.card ≠ 1)) =
              (Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k))) := by
          ext I
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not, Finset.mem_image]
          constructor
          · intro h1; obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1; exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩; exact Finset.card_singleton i
        rw [hset_eq, hk_im]
      rw [hsing, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsp
      omega
    rw [← hTargetClq_card]
    symm
    refine Finset.card_bij (fun I _ => I.map centerEmb) ?_ ?_ ?_
    · intro I hI
      simp only [TargetClq, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      have hleaf0 : (leafOcc (I.map centerEmb)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [leafOcc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨v, hv⟩ := hi
        exact Finset.disjoint_left.1 (hC_disj_L i)
          (Finset.map_subset_map.2 (Finset.subset_univ I) (Finset.mem_inter.1 hv).1)
          (Finset.mem_inter.1 hv).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hleaf0⟩
      by_cases h0 : I.card = 0
      · rw [Finset.card_eq_zero.1 h0]; simp
      · refine altSum_ne_zero_of_clique G (I.map centerEmb) (by rw [Finset.card_map]; omega) ?_
        intro u hu v hv huv
        rcases Finset.mem_map.1 hu with ⟨a, _, rfl⟩
        rcases Finset.mem_map.1 hv with ⟨b, _, rfl⟩
        exact hadj_CC a b (fun hEq => huv (hEq ▸ rfl))
    · intro I₁ _ I₂ _ hEq
      ext i
      have := congrArg (fun S => centerEmb i ∈ S) hEq
      simpa using this
    · intro S hS
      simp only [NZ_clq, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hS_sub_C : S ⊆ Centers := by
        intro v hvS
        rcases hPart_univ v with hvC | ⟨i, hvi⟩
        · exact hvC
        · have hi_occ : i ∈ leafOcc S := by
            simp only [leafOcc, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨v, Finset.mem_inter.2 ⟨hvS, hvi⟩⟩
          have hpos : 1 ≤ (leafOcc S).card := Finset.card_pos.2 ⟨i, hi_occ⟩
          omega
      let I : Finset (Fin k) := Finset.univ.filter (fun i => centerEmb i ∈ S)
      have hmap_eq : I.map centerEmb = S := by
        ext v
        simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hiS, rfl⟩; exact hiS
        · intro hvS
          rcases Finset.mem_map.1 (hS_sub_C hvS) with ⟨i, _, rfl⟩
          exact ⟨i, hvS, rfl⟩
      refine ⟨I, ?_, hmap_eq⟩
      simp only [TargetClq, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hcard1
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.1 hcard1
      have hS_sing : S = {centerEmb i} := by rw [← hmap_eq, hi_eq]; simp
      apply hS.1
      rw [hS_sing]
      rw [altSum_erase_sub G {centerEmb i} (Finset.mem_singleton_self _)]
      simp
  -- Count NZ_one: bijects with (i : Fin k) × (K ⊆ univ.erase i) × (W ∈ (Leaves i).powerset.erase ∅),
  -- cardinality 2^(k - 1) * ∑ i, (2^(l i) - 1)!
  set OneIdx := (Finset.univ : Finset (Fin k)).sigma
    (fun i => ((Finset.univ.erase i : Finset (Fin k)).powerset) ×ˢ ((Leaves i).powerset.erase ∅))
  have hOneIdx_card : OneIdx.card = 2 ^ (k - 1) * ∑ i : Fin k, (2 ^ l i - 1) := by
    simp only [OneIdx, Finset.card_sigma, Finset.card_product, Finset.card_powerset,
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.empty_mem_powerset _), hLeaves_card,
      Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
  have hNZ_one_card : NZ_one.card = OneIdx.card := by
    symm
    refine Finset.card_bij
      (fun item _ => insert (centerEmb item.1) ((item.2.1.map centerEmb) ∪ item.2.2)) ?_ ?_ ?_
    · rintro ⟨i, K, W⟩ hitem
      simp only [OneIdx, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_powerset, Finset.mem_erase] at hitem
      rcases hitem with ⟨hK_sub, hW_ne, hW_sub⟩
      set S := insert (centerEmb i) ((K.map centerEmb) ∪ W)
      have hSL_i : S ∩ Leaves i = W := by
        ext v
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hvK | hvW, hvL⟩
          · exact (Finset.disjoint_left.1 (hC_disj_L i)
              (Finset.mem_map_of_mem centerEmb (Finset.mem_univ i)) hvL).elim
          · exact (Finset.disjoint_left.1 (hC_disj_L i)
              (Finset.map_subset_map.2 (Finset.subset_univ K) hvK) hvL).elim
          · exact hvW
        · intro hvW
          exact ⟨Or.inr (Or.inr hvW), hW_sub hvW⟩
      have hSL_j : ∀ j : Fin k, j ≠ i → S ∩ Leaves j = ∅ := by
        intro j hji
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rcases Finset.mem_inter.1 hv with ⟨hvS, hvLj⟩
        simp only [S, Finset.mem_insert, Finset.mem_union] at hvS
        rcases hvS with rfl | hvK | hvW
        · exact Finset.disjoint_left.1 (hC_disj_L j)
            (Finset.mem_map_of_mem centerEmb (Finset.mem_univ i)) hvLj
        · exact Finset.disjoint_left.1 (hC_disj_L j)
            (Finset.map_subset_map.2 (Finset.subset_univ K) hvK) hvLj
        · exact Finset.disjoint_left.1 (hL_disj i j hji.symm) (hW_sub hvW) hvLj
      have hocc_S : leafOcc S = {i} := by
        ext j
        simp only [leafOcc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji
          simp [hSL_i, Finset.nonempty_iff_ne_empty.2 hW_ne]
        · simp [hji, hSL_j j hji]
      -- Evaluate altSum G S = -1 ≠ 0 via hLeaf_reduce!
      have halt_S : altSum G S = -1 := by
        have hne_i : (S ∩ Leaves i).Nonempty := by
          rw [hSL_i]; exact Finset.nonempty_iff_ne_empty.2 hW_ne
        rw [hLeaf_reduce i S hne_i, if_pos (Finset.mem_insert_self _ _)]
        have hT_empty :
            S.filter (fun u => u ∉ Insert.insert (centerEmb i) (Leaves i) ∧ ¬ G.Adj (centerEmb i) u) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          rcases Finset.mem_filter.1 hu with ⟨huS, hnot_in, hnadj⟩
          simp only [S, Finset.mem_insert, Finset.mem_union] at huS
          rcases huS with rfl | huK | huW
          · exact hnot_in (Finset.mem_insert_self _ _)
          · rcases Finset.mem_map.1 huK with ⟨j, hjK, rfl⟩
            have hji : j ≠ i := (Finset.mem_erase.1 (hK_sub hjK)).1
            exact hnadj (hadj_CC i j hji.symm)
          · exact hnot_in (Finset.mem_insert_of_mem (hW_sub huW))
        rw [hT_empty, altSum_empty]
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [halt_S]; decide⟩,
        by rw [hocc_S]; simp⟩
    · rintro ⟨i₁, K₁, W₁⟩ h₁ ⟨i₂, K₂, W₂⟩ h₂ hEq
      dsimp at hEq
      simp only [OneIdx, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_powerset, Finset.mem_erase] at h₁ h₂
      -- Recover i₁ = i₂ from W₁ ⊆ Leaves i₁ being nonempty
      obtain ⟨w, hw₁⟩ := Finset.nonempty_iff_ne_empty.2 h₁.2.1
      have hw_in₂ : w ∈ insert (centerEmb i₂) ((K₂.map centerEmb) ∪ W₂) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hw₁)
      have hwW₂ : w ∈ W₂ := by
        simp only [Finset.mem_insert, Finset.mem_union] at hw_in₂
        rcases hw_in₂ with hEqC | hwK₂ | hwW₂
        · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
            (hEqC ▸ Finset.mem_map_of_mem centerEmb (Finset.mem_univ i₂)) (h₁.2.2 hw₁)).elim
        · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
            (Finset.map_subset_map.2 (Finset.subset_univ K₂) hwK₂) (h₁.2.2 hw₁)).elim
        · exact hwW₂
      have hi_eq : i₁ = i₂ := by
        by_contra hij
        exact Finset.disjoint_left.1 (hL_disj i₁ i₂ hij) (h₁.2.2 hw₁) (h₂.2.2 hwW₂)
      cases hi_eq
      have hW_eq : W₁ = W₂ := by
        ext v
        constructor
        · intro hv₁
          have hv_in : v ∈ insert (centerEmb i₁) ((K₂.map centerEmb) ∪ W₂) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hv₁)
          simp only [Finset.mem_insert, Finset.mem_union] at hv_in
          rcases hv_in with hC | hK | hW
          · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
              (hC ▸ Finset.mem_map_of_mem centerEmb (Finset.mem_univ i₁)) (h₁.2.2 hv₁)).elim
          · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
              (Finset.map_subset_map.2 (Finset.subset_univ K₂) hK) (h₁.2.2 hv₁)).elim
          · exact hW
        · intro hv₂
          have hv_in : v ∈ insert (centerEmb i₁) ((K₁.map centerEmb) ∪ W₁) :=
            hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hv₂)
          simp only [Finset.mem_insert, Finset.mem_union] at hv_in
          rcases hv_in with hC | hK | hW
          · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
              (hC ▸ Finset.mem_map_of_mem centerEmb (Finset.mem_univ i₁)) (h₂.2.2 hv₂)).elim
          · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
              (Finset.map_subset_map.2 (Finset.subset_univ K₁) hK) (h₂.2.2 hv₂)).elim
          · exact hW
      have hK_eq : K₁ = K₂ := by
        ext j
        by_cases hji : j = i₁
        · rw [hji]
          have hn1 : i₁ ∉ K₁ := fun h => (Finset.mem_erase.1 (h₁.1 h)).1 rfl
          have hn2 : i₁ ∉ K₂ := fun h => (Finset.mem_erase.1 (h₂.1 h)).1 rfl
          simp [hn1, hn2]
        · constructor
          · intro hj1
            have hv_in : centerEmb j ∈ insert (centerEmb i₁) ((K₂.map centerEmb) ∪ W₂) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_map_of_mem centerEmb hj1))
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, exists_eq_right,
              EmbeddingLike.apply_eq_iff_eq] at hv_in
            rcases hv_in with hEq_ji | hj2 | hw2
            · exact (hji hEq_ji).elim
            · exact hj2
            · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
                (Finset.mem_map_of_mem centerEmb (Finset.mem_univ j)) (h₂.2.2 hw2)).elim
          · intro hj2
            have hv_in : centerEmb j ∈ insert (centerEmb i₁) ((K₁.map centerEmb) ∪ W₁) :=
              hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_map_of_mem centerEmb hj2))
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, exists_eq_right,
              EmbeddingLike.apply_eq_iff_eq] at hv_in
            rcases hv_in with hEq_ji | hj1 | hw1
            · exact (hji hEq_ji).elim
            · exact hj1
            · exact (Finset.disjoint_left.1 (hC_disj_L i₁)
                (Finset.mem_map_of_mem centerEmb (Finset.mem_univ j)) (h₁.2.2 hw1)).elim
      cases hW_eq
      cases hK_eq
      rfl
    · intro S hS
      simp only [NZ_one, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨i, hi_occ⟩ := Finset.card_eq_one.1 hS.2
      have hi_mem : i ∈ leafOcc S := by rw [hi_occ]; simp
      simp only [leafOcc, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      have hci_S : centerEmb i ∈ S := by
        by_contra hnot_ci
        apply hS.1
        rw [hLeaf_reduce i S hi_mem, if_neg hnot_ci]
      let K : Finset (Fin k) := (Finset.univ.erase i).filter (fun j => centerEmb j ∈ S)
      let W : Finset (Fin n) := S ∩ Leaves i
      refine ⟨⟨i, K, W⟩, ?_, ?_⟩
      · simp only [OneIdx, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_powerset, Finset.mem_erase]
        exact ⟨Finset.filter_subset _ _, hi_mem.ne_empty, Finset.inter_subset_right⟩
      · ext v
        dsimp only
        simp only [K, W, Finset.mem_insert, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_inter]
        constructor
        · rintro (rfl | ⟨j, ⟨_, hjS⟩, rfl⟩ | ⟨hvS, _⟩)
          · exact hci_S
          · exact hjS
          · exact hvS
        · intro hvS
          rcases hPart_univ v with hvC | ⟨j, hvLj⟩
          · rcases Finset.mem_map.1 hvC with ⟨j, _, rfl⟩
            by_cases hji : j = i
            · rw [hji]; exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨j, ⟨hji, hvS⟩, rfl⟩)
          · have hj_occ : j ∈ leafOcc S := by
              simp only [leafOcc, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨v, Finset.mem_inter.2 ⟨hvS, hvLj⟩⟩
            rw [hi_occ, Finset.mem_singleton] at hj_occ
            rw [hj_occ] at hvLj
            exact Or.inr (Or.inr ⟨hvS, hvLj⟩)
  -- Sum NZ = NZ_clq ∪ NZ_one!
  rw [hNZ_union, Finset.card_union_of_disjoint hNZ_disj, hNZ_clq_card, hNZ_one_card, hOneIdx_card]
  unfold cliqueLeavesVal
  have hk_lt_2k : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k
  omega

/-- Elementary `List.foldl min` properties for `aCode n`. -/
lemma foldl_min_props {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    (L.foldl (fun best g => min best (f g)) init ≤ init) ∧
    (∀ g ∈ L, L.foldl (fun best g => min best (f g)) init ≤ f g) ∧
    (L.foldl (fun best g => min best (f g)) init = init ∨
      ∃ g ∈ L, L.foldl (fun best g => min best (f g)) init = f g) := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min init (f x))
    refine ⟨le_trans h1 (Nat.min_le_left _ _), ?_, ?_⟩
    · rintro g (rfl | hg)
      · exact le_trans h1 (Nat.min_le_right _ _)
      · exact h2 g hg
    · rcases h3 with hEq | ⟨g, hg, hEq⟩
      · by_cases hle : init ≤ f x
        · rw [Nat.min_eq_left hle] at hEq ⊢
          exact Or.inl hEq
        · rw [Nat.min_eq_right (by omega)] at hEq ⊢
          exact Or.inr ⟨x, Or.inl rfl, hEq⟩
      · exact Or.inr ⟨g, Or.inr hg, hEq⟩

/-- **Complete Resolution on `aCode n`:**
For every `n ≥ 1`, `IsLeast {v | ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ, ...} (aCode n)`. -/
theorem clique_with_leaves_aCode (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (aCode n) := by
  unfold aCode
  obtain ⟨hle_init, hle_all, heq_or_mem⟩ := foldl_min_props (graphsCode n) (termsCode n) (2 ^ n)
  -- First prove lowerBounds: for EVERY valid (k, l), aCode n ≤ cliqueLeavesVal k l
  have hlower : ∀ v ∈ {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)},
      (graphsCode n).foldl (fun best g => min best (termsCode n g)) (2 ^ n) ≤ v := by
    rintro v ⟨k, hk1, hkn, l, hsum, rfl⟩
    obtain ⟨g, hg_mem, hg_terms⟩ := exists_graphsCode_with_terms_eq_cliqueLeavesVal n k hk1 hkn l hsum
    have hle := hle_all g hg_mem
    rw [hg_terms] at hle
    exact hle
  -- Also show foldl < 2^n using k = 1, l = fun _ => n - 1, so foldl = termsCode n g_min for some g_min ∈ graphsCode n!
  have hlt_2n :
      (graphsCode n).foldl (fun best g => min best (termsCode n g)) (2 ^ n) < 2 ^ n := by
    have hv1 : 2 ^ (n - 1) - 1 ∈ {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
        (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)} := by
      refine ⟨1, le_rfl, hn, fun _ => n - 1, by simp, ?_⟩
      simp
    have hle1 := hlower (2 ^ (n - 1) - 1) hv1
    have hpow_lt : 2 ^ (n - 1) - 1 < 2 ^ n := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        nth_rw 1 [this]; rw [pow_succ]; ring
      have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    omega
  rcases heq_or_mem with hEq_init | ⟨g_min, hg_min_mem, hEq_min⟩
  · omega
  · -- Decode g_min to a connected SimpleGraph (Fin n) and apply exists_clique_leaves_le_nonzero_altSum!
    have hg_valid : ValidCode n g_min := (mem_graphsCode_iff n g_min).1 hg_min_mem
    have hconn : (decodeGraph n g_min).Connected := decodeGraph_connected hn hg_valid
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨k', hk'1, hk'n, l', hsum_l', hlb_nz⟩ :=
      exists_clique_leaves_le_nonzero_altSum (decodeGraph n g_min) hconn
    simp only [Fintype.card_fin] at hk'n hsum_l'
    have hbridge := one_add_termsCode_eq_card_nz hg_valid
    have hlb_terms : cliqueLeavesVal k' l' ≤ termsCode n g_min := by omega
    set v' := 2 ^ k' - k' - 1 + 2 ^ (k' - 1) * ∑ i, (2 ^ l' i - 1)
    have hv'_mem : v' ∈ {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
        (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)} :=
      ⟨k', hk'1, hk'n, l', hsum_l', rfl⟩
    have hub_v' := hlower v' hv'_mem
    have hEq_v' :
        (graphsCode n).foldl (fun best g => min best (termsCode n g)) (2 ^ n) = v' := by
      change cliqueLeavesVal k' l' ≤ termsCode n g_min at hlb_terms
      unfold cliqueLeavesVal at hlb_terms
      change _ ≤ v' at hub_v'
      omega
    refine ⟨?_, hlower⟩
    rw [hEq_v']
    exact hv'_mem

end CliqueWithLeavesEncoding

end FormalOeisA402716
