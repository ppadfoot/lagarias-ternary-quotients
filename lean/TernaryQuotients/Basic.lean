/-
Copyright (c) 2026 Timofei Iuzhakov. All rights reserved.
Released under the CC BY 4.0 license, like the paper it formalizes.

# Ternary Cantor numbers: basic definitions

This file sets up the objects of the paper
*Integer quotients of ternary Cantor numbers: linear growth and oscillation in
Lagarias's Problem 1.10* (T. Iuzhakov, version 4, 19 December 2026).

* `tdig n i`  – the ternary digit of `n` in position `i` (least significant first);
* `D`        – the set `𝒟` of nonnegative integers whose ternary digits are `0` or `1`;
* `V`        – the set `𝒱 = ℕ ∩ (𝒟⁺/𝒟⁺)` of integer quotients;
* `low3 M`   – `ℓ₃(M)`, the least significant nonzero ternary digit of `M`;
* `O3`, `Oinf`, `F` – the local obstruction set `𝒪₃`, the real obstruction set `𝒪_∞`
  and the sporadic exceptional set `ℱ` of Bai–Meleshko–Riasat–Shallit;
* `cnt s n`  – `#(s ∩ [1, n])`; the counting function `M_C` is defined in `Counting`.
-/
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace TernaryQuotients

open Finset

/-! ## Ternary digits -/

/-- The ternary digit of `n` in position `i` (positions counted from the units digit). -/
def tdig (n i : ℕ) : ℕ := n / 3 ^ i % 3

lemma tdig_zero (n : ℕ) : tdig n 0 = n % 3 := by simp [tdig]

lemma tdig_succ (n i : ℕ) : tdig n (i + 1) = tdig (n / 3) i := by
  simp [tdig, pow_succ', Nat.div_div_eq_div_mul]

lemma tdig_lt (n i : ℕ) : tdig n i < 3 := Nat.mod_lt _ (by norm_num)

/-- `𝒟`: the nonnegative integers all of whose ternary digits are `0` or `1`. -/
def D : Set ℕ := {n | ∀ i, tdig n i ≤ 1}

/-- The digit-recursive description of `𝒟` (valid for every `n`, including `0`). -/
lemma mem_D_iff (n : ℕ) : n ∈ D ↔ n % 3 ≤ 1 ∧ n / 3 ∈ D := by
  constructor
  · intro h
    exact ⟨by simpa [tdig_zero] using h 0, fun i => by simpa [tdig_succ] using h (i + 1)⟩
  · rintro ⟨h0, h1⟩ i
    cases i with
    | zero => simpa [tdig_zero] using h0
    | succ i => simpa [tdig_succ] using h1 i

lemma zero_mem_D : (0 : ℕ) ∈ D := fun i => by simp [tdig]

lemma one_mem_D : (1 : ℕ) ∈ D := by
  rw [mem_D_iff]; exact ⟨by norm_num, by simpa using zero_mem_D⟩

lemma mod_three_le_one_of_mem_D {n : ℕ} (h : n ∈ D) : n % 3 ≤ 1 := ((mem_D_iff n).1 h).1

lemma div_three_mem_D {n : ℕ} (h : n ∈ D) : n / 3 ∈ D := ((mem_D_iff n).1 h).2

/-- Agreement with the paper's definition via the list of ternary digits. -/
lemma mem_D_iff_digits (n : ℕ) : n ∈ D ↔ ∀ d ∈ Nat.digits 3 n, d ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [zero_mem_D]
    · rw [mem_D_iff, Nat.digits_def' (by norm_num) hn, ih (n / 3) (Nat.div_lt_self hn (by norm_num))]
      simp

/-- Decision procedure for `𝒟` by structural recursion on a fuel parameter. -/
def isDB : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, n => n == 0 || (decide (n % 3 ≤ 1) && isDB f (n / 3))

lemma isDB_iff (f n : ℕ) (hf : n < 3 ^ f) : isDB f n = true ↔ n ∈ D := by
  induction f generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hf
    subst hf; simp [isDB, zero_mem_D]
  | succ f ih =>
    have : n / 3 < 3 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hf; linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [isDB, zero_mem_D]
    · rw [isDB, Bool.or_eq_true, Bool.and_eq_true, ih _ this, decide_eq_true_iff]
      simp only [beq_iff_eq, hn.ne', false_or]
      exact (mem_D_iff n).symm

instance : DecidablePred (· ∈ D) := fun n =>
  decidable_of_iff (isDB n n = true) (isDB_iff n n (Nat.lt_pow_self (by norm_num)))

/-! ## Elementary closure properties of `𝒟` -/

lemma mem_D_three_mul {n : ℕ} : 3 * n ∈ D ↔ n ∈ D := by
  rw [mem_D_iff]; simp [Nat.mul_div_cancel_left n (by norm_num : 0 < 3)]

lemma mem_D_pow_mul {n : ℕ} (r : ℕ) : 3 ^ r * n ∈ D ↔ n ∈ D := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, mem_D_three_mul, ih]

lemma pow_mem_D (r : ℕ) : 3 ^ r ∈ D := by
  simpa using (mem_D_pow_mul r (n := 1)).2 one_mem_D

/-- Concatenation of digit strings: if `x ∈ 𝒟` occupies the first `r` positions and `y ∈ 𝒟`,
then `x + 3^r y ∈ 𝒟`. -/
lemma concat_mem_D {x y : ℕ} (r : ℕ) (hx : x ∈ D) (hxr : x < 3 ^ r) (hy : y ∈ D) :
    x + 3 ^ r * y ∈ D := by
  induction r generalizing x with
  | zero =>
    have : x = 0 := by simpa using hxr
    subst this; simpa using hy
  | succ r ih =>
    rw [mem_D_iff]
    have h1 : (x + 3 ^ (r + 1) * y) % 3 = x % 3 := by
      rw [pow_succ', mul_assoc]; simp [Nat.add_mul_mod_self_left]
    have h2 : (x + 3 ^ (r + 1) * y) / 3 = x / 3 + 3 ^ r * y := by
      rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by norm_num)]
    refine ⟨h1 ▸ mod_three_le_one_of_mem_D hx, h2 ▸ ih (div_three_mem_D hx) ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hxr; exact hxr

lemma mod_pow_mem_D {n : ℕ} (r : ℕ) (h : n ∈ D) : n % 3 ^ r ∈ D := by
  induction r generalizing n with
  | zero => simp only [pow_zero, Nat.mod_one]; exact zero_mem_D
  | succ r ih =>
    rw [mem_D_iff]
    have hmod : n % 3 ^ (r + 1) % 3 = n % 3 := by
      rw [pow_succ']; exact Nat.mod_mul_right_mod n 3 (3 ^ r)
    have hdiv : n % 3 ^ (r + 1) / 3 = n / 3 % 3 ^ r := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    exact ⟨hmod ▸ mod_three_le_one_of_mem_D h, hdiv ▸ ih (div_three_mem_D h)⟩

lemma div_pow_mem_D {n : ℕ} (r : ℕ) (h : n ∈ D) : n / 3 ^ r ∈ D := by
  induction r generalizing n with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact ih (div_three_mem_D h)

/-- A member of `𝒟` below `3^k` is at most `(3^k - 1)/2`. -/
lemma two_mul_add_one_le_of_mem_D {n k : ℕ} (h : n ∈ D) (hk : n < 3 ^ k) : 2 * n + 1 ≤ 3 ^ k := by
  induction k generalizing n with
  | zero => simp at hk; subst hk; simp
  | succ k ih =>
    have h3 : n / 3 < 3 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hk; exact hk
    have := ih (div_three_mem_D h) h3
    have hm := mod_three_le_one_of_mem_D h
    have := Nat.div_add_mod n 3
    rw [pow_succ]; omega

/-- The repunit `(3^n - 1)/2 = 11⋯1₃`, written without division. -/
def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 3 * rep n

lemma two_mul_rep_add_one (n : ℕ) : 2 * rep n + 1 = 3 ^ n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, pow_succ]; omega

lemma rep_mem_D (n : ℕ) : rep n ∈ D := by
  induction n with
  | zero => exact zero_mem_D
  | succ n ih =>
    rw [rep, mem_D_iff]; constructor
    · omega
    · have : (1 + 3 * rep n) / 3 = rep n := by omega
      rw [this]; exact ih

/-! ## The least significant nonzero ternary digit -/

/-- `ℓ₃(M)`: the least significant nonzero ternary digit of `M` (and `0` for `M = 0`). -/
def low3 (M : ℕ) : ℕ :=
  if M = 0 then 0 else if M % 3 = 0 then low3 (M / 3) else M % 3
decreasing_by omega

lemma low3_zero : low3 0 = 0 := by rw [low3]; simp

lemma low3_three_mul {m : ℕ} (hm : 0 < m) : low3 (3 * m) = low3 m := by
  rw [low3]; simp [hm.ne', Nat.mul_div_cancel_left m (by norm_num : 0 < 3)]

lemma low3_of_mod {M : ℕ} (h : M % 3 ≠ 0) : low3 M = M % 3 := by
  rw [low3]; have : M ≠ 0 := by rintro rfl; simp at h
  simp [this, h]

lemma low3_pow_mul {m : ℕ} (hm : 0 < m) (r : ℕ) : low3 (3 ^ r * m) = low3 m := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, low3_three_mul (by positivity), ih]

lemma low3_pos {M : ℕ} (hM : 0 < M) : low3 M = 1 ∨ low3 M = 2 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases h : M % 3 = 0
    · obtain ⟨m, rfl⟩ : 3 ∣ M := Nat.dvd_of_mod_eq_zero h
      rw [low3_three_mul (by omega)]; exact ih m (by omega) (by omega)
    · rw [low3_of_mod h]; omega

/-- Writing `M = 3^v m` with `3 ∤ m`. -/
lemma exists_pow_mul {M : ℕ} (hM : 0 < M) : ∃ v m, M = 3 ^ v * m ∧ m % 3 ≠ 0 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases h : M % 3 = 0
    · obtain ⟨m, rfl⟩ : 3 ∣ M := Nat.dvd_of_mod_eq_zero h
      obtain ⟨v, m', h1, h2⟩ := ih m (by omega) (by omega)
      exact ⟨v + 1, m', by rw [h1, pow_succ', mul_assoc], h2⟩
    · exact ⟨0, M, by simp, h⟩

/-- `ℓ₃(M)` is the residue modulo `3` of `M / 3^{v₃(M)}`, as in the paper: if `M = 3^v m` with
`3 ∤ m`, then `ℓ₃(M) = m mod 3`. -/
lemma low3_eq_of_eq_pow_mul {M v m : ℕ} (hM : M = 3 ^ v * m) (hm : m % 3 ≠ 0) :
    low3 M = m % 3 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [hM, low3_pow_mul hm0, low3_of_mod hm]

/-- `ℓ₃` is multiplicative modulo `3`. -/
lemma low3_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : low3 (a * b) = low3 a * low3 b % 3 := by
  obtain ⟨u, a', rfl, ha'⟩ := exists_pow_mul ha
  obtain ⟨v, b', rfl, hb'⟩ := exists_pow_mul hb
  have ha0 : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; simp at ha')
  have hb0 : 0 < b' := Nat.pos_of_ne_zero (by rintro rfl; simp at hb')
  have e : 3 ^ u * a' * (3 ^ v * b') = 3 ^ (u + v) * (a' * b') := by ring
  have hab : a' * b' % 3 ≠ 0 := by
    rw [Nat.mul_mod]; have := Nat.mod_lt a' (show 3 > 0 by norm_num)
    have := Nat.mod_lt b' (show 3 > 0 by norm_num)
    interval_cases (a' % 3) <;> interval_cases (b' % 3) <;> simp_all
  rw [e, low3_pow_mul (Nat.mul_pos ha0 hb0), low3_pow_mul ha0, low3_pow_mul hb0,
    low3_of_mod hab, low3_of_mod ha', low3_of_mod hb', Nat.mul_mod]

/-- A positive member of `𝒟` has least significant nonzero digit `1`. -/
lemma low3_of_mem_D {n : ℕ} (hn : 0 < n) (h : n ∈ D) : low3 n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h3 : n % 3 = 0
    · obtain ⟨m, rfl⟩ : 3 ∣ n := Nat.dvd_of_mod_eq_zero h3
      rw [low3_three_mul (by omega)]
      exact ih m (by omega) (by omega) (mem_D_three_mul.1 h)
    · rw [low3_of_mod h3]; have := mod_three_le_one_of_mem_D h; omega

/-! ## Quotients, obstructions and the counting function -/

/-- `𝒱 = ℕ ∩ (𝒟⁺/𝒟⁺)`: the positive integers `M` admitting a *witness* `N ∈ 𝒟⁺` with
`MN ∈ 𝒟`. -/
def V : Set ℕ := {M | 0 < M ∧ ∃ N, 0 < N ∧ N ∈ D ∧ M * N ∈ D}

/-- The definition of `V` agrees with `ℕ ∩ (𝒟⁺/𝒟⁺)`. -/
lemma mem_V_iff_quotient (M : ℕ) :
    M ∈ V ↔ 0 < M ∧ ∃ Z N, Z ∈ D ∧ 0 < Z ∧ N ∈ D ∧ 0 < N ∧ Z = M * N := by
  constructor
  · rintro ⟨hM, N, hN, hND, hMN⟩
    exact ⟨hM, M * N, N, hMN, Nat.mul_pos hM hN, hND, hN, rfl⟩
  · rintro ⟨hM, Z, N, hZ, -, hND, hN, rfl⟩
    exact ⟨hM, N, hN, hND, hZ⟩

/-- The local obstruction set `𝒪₃ = {M ∈ ℕ : ℓ₃(M) = 2}`. -/
def O3 : Set ℕ := {M | 0 < M ∧ low3 M = 2}

/-- The real obstruction set `𝒪_∞ = ℕ ∩ ⋃_j [3^{j+1}/2, 2·3^j]`. -/
def Oinf : Set ℕ := {M | 0 < M ∧ ∃ j, 3 * 3 ^ j ≤ 2 * M ∧ M ≤ 2 * 3 ^ j}

/-- The sporadic exceptional set `ℱ = ℕ ∖ (𝒱 ∪ 𝒪₃ ∪ 𝒪_∞)`. -/
def F : Set ℕ := {M | 0 < M ∧ M ∉ V ∧ M ∉ O3 ∧ M ∉ Oinf}

open Classical in
/-- `#{1 ≤ M ≤ n : M ∈ s}`. -/
noncomputable def cnt (s : Set ℕ) (n : ℕ) : ℕ := ((Icc 1 n).filter (· ∈ s)).card

lemma cnt_zero (s : Set ℕ) : cnt s 0 = 0 := by simp [cnt]

open Classical in
lemma cnt_succ (s : Set ℕ) (n : ℕ) : cnt s (n + 1) = cnt s n + if n + 1 ∈ s then 1 else 0 := by
  unfold cnt
  rw [← insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma cnt_mono (s : Set ℕ) {m n : ℕ} (h : m ≤ n) : cnt s m ≤ cnt s n := by
  classical
  unfold cnt
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

lemma cnt_le (s : Set ℕ) (n : ℕ) : cnt s n ≤ n := by
  classical
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

/-- Two sets with the same members in `(m, n]` gain the same number of elements there. -/
lemma cnt_sub_eq {s t : Set ℕ} {m n : ℕ} (hmn : m ≤ n) (h : ∀ x, m < x → x ≤ n → (x ∈ s ↔ x ∈ t)) :
    cnt s n + cnt t m = cnt t n + cnt s m := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp only [add_zero]; omega
  | succ d ih =>
    rw [← add_assoc, cnt_succ, cnt_succ]
    have := ih (by omega) (fun x h1 h2 => h x h1 (by omega))
    have hx := h (m + d + 1) (by omega) le_rfl
    by_cases hs : m + d + 1 ∈ s
    · have ht := hx.1 hs; simp [hs, ht]; omega
    · have ht : m + d + 1 ∉ t := fun ht => hs (hx.2 ht)
      simp [hs, ht]; omega

/-- If no element of `(m, n]` lies in `s`, the count does not change. -/
lemma cnt_const {s : Set ℕ} {m n : ℕ} (hmn : m ≤ n) (h : ∀ x, m < x → x ≤ n → x ∉ s) :
    cnt s n = cnt s m := by
  have := cnt_sub_eq (s := s) (t := ∅) hmn (fun x h1 h2 =>
    ⟨fun hx => absurd hx (h x h1 h2), fun hx => absurd hx (Set.notMem_empty x)⟩)
  have h0 : ∀ k, cnt (∅ : Set ℕ) k = 0 := by intro k; simp [cnt]
  rw [h0, h0] at this; omega

end TernaryQuotients
