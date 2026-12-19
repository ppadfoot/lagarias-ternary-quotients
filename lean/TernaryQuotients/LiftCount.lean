import TernaryQuotients.FamilyDimension

/-!
# Corollary 5.3: counting the lifted multipliers `3^r M_k`

The multipliers `3^r M_k` (`r, k ≥ 0`) all lie in `F ∩ (H \ V)` (`pow_mul_Mk_mem`), and
`(r, k) ↦ 3^r M_k` is injective (`pow_mul_Mk_injective`).  Here we prove the counting
statement of Corollary 5.3: the number of such multipliers up to `X` is
`(log₃ X)² / 8 + O(log 2X)`.
-/

namespace TernaryQuotients

open Finset

/-- The set of all multipliers `3^r M_k`. -/
def Lift : Set ℕ := {M | ∃ r k, M = 3 ^ r * Mk k}

/-- The number of multipliers `3^r M_k` up to `X`. -/
noncomputable def LC (X : ℝ) : ℕ := cnt Lift ⌊X⌋₊

/-- `G n = #{(r, k) : r + 4k ≤ n}`. -/
def G (n : ℕ) : ℕ := ((range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 + 4 * p.2 ≤ n)).card

lemma G_step (n : ℕ) : G (n + 4) = G n + (n + 5) := by
  unfold G
  set S := (range (n + 4 + 1) ×ˢ range (n + 4 + 1)).filter (fun p => p.1 + 4 * p.2 ≤ n + 4)
  set T := (range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 + 4 * p.2 ≤ n)
  have i1 : Function.Injective (fun r : ℕ => (r, 0)) := fun a b h => by simpa using h
  have i2 : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2 + 1)) := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  set A := (range (n + 5)).image (fun r : ℕ => (r, 0))
  set B := T.image (fun p : ℕ × ℕ => (p.1, p.2 + 1))
  have hS : S = A ∪ B := by
    ext ⟨r, k⟩
    simp only [S, A, B, T, mem_filter, mem_product, mem_range, mem_union, mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases k with _ | k
      · exact Or.inl ⟨r, by omega, rfl, rfl⟩
      · exact Or.inr ⟨r, k, ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩
    · rintro (⟨a, h1, rfl, rfl⟩ | ⟨a, b, ⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨r, k⟩ hA hB
    simp only [A, B, mem_image, Prod.exists, Prod.mk.injEq] at hA hB
    obtain ⟨_, _, _, rfl⟩ := hA
    obtain ⟨_, _, _, _, h⟩ := hB
    omega
  rw [hS, card_union_of_disjoint hd, card_image_of_injective _ i1,
    card_image_of_injective _ i2, card_range]
  omega

/-- `n² ≤ 8 G(n) ≤ n² + 6n + 23`. -/
lemma G_bounds (n : ℕ) : n ^ 2 ≤ 8 * G n ∧ 8 * G n ≤ n ^ 2 + 6 * n + 23 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨h1, h2⟩ := ih m (by omega)
      rw [G_step]
      constructor <;> nlinarith

lemma Mk_ge (k : ℕ) : 601 * 3 ^ (4 * k) ≤ Mk k := by
  unfold Mk; have : 1 ≤ 3 ^ (4 * k) := Nat.one_le_pow _ _ (by norm_num); omega

lemma Mk_le (k : ℕ) : Mk k ≤ 621 * 3 ^ (4 * k) := by unfold Mk; omega

/-- Upper bound: every multiplier `3^r M_k ≤ n` has `r + 4k ≤ log₃ ⌊n / 601⌋`. -/
lemma cnt_Lift_le (n : ℕ) : cnt Lift n ≤ G (Nat.log 3 (n / 601)) := by
  classical
  set Y := Nat.log 3 (n / 601)
  unfold cnt G
  set P := (range (Y + 1) ×ˢ range (Y + 1)).filter (fun p => p.1 + 4 * p.2 ≤ Y)
  have hsub : (Icc 1 n).filter (· ∈ Lift) ⊆ P.image (fun p : ℕ × ℕ => 3 ^ p.1 * Mk p.2) := by
    intro M hM
    simp only [mem_filter, mem_Icc] at hM
    obtain ⟨⟨_, hMn⟩, r, k, rfl⟩ := hM
    have h1 : 601 * 3 ^ (r + 4 * k) ≤ n := by
      calc 601 * 3 ^ (r + 4 * k) = 3 ^ r * (601 * 3 ^ (4 * k)) := by rw [pow_add]; ring
        _ ≤ 3 ^ r * Mk k := Nat.mul_le_mul_left _ (Mk_ge k)
        _ ≤ n := hMn
    have h2 : 3 ^ (r + 4 * k) ≤ n / 601 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    have h3 : r + 4 * k ≤ Y := Nat.le_log_of_pow_le (by norm_num) h2
    simp only [mem_image, P, mem_filter, mem_product, mem_range, Prod.exists]
    exact ⟨r, k, ⟨⟨by omega, by omega⟩, h3⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- Lower bound: every pair with `r + 4k ≤ log₃ ⌊n / 621⌋` gives a multiplier `≤ n`. -/
lemma le_cnt_Lift (n : ℕ) (hn : 621 ≤ n) : G (Nat.log 3 (n / 621)) ≤ cnt Lift n := by
  classical
  set Y := Nat.log 3 (n / 621)
  unfold cnt G
  set P := (range (Y + 1) ×ˢ range (Y + 1)).filter (fun p => p.1 + 4 * p.2 ≤ Y)
  have hY : 3 ^ Y ≤ n / 621 := Nat.pow_log_le_self 3 (by omega)
  have hY' : 621 * 3 ^ Y ≤ n := by
    have := (Nat.le_div_iff_mul_le (by norm_num)).1 hY; linarith
  have hsub : P.image (fun p : ℕ × ℕ => 3 ^ p.1 * Mk p.2) ⊆ (Icc 1 n).filter (· ∈ Lift) := by
    intro M hM
    simp only [mem_image, P, mem_filter, mem_product, mem_range, Prod.exists] at hM
    obtain ⟨r, k, ⟨_, hrk⟩, rfl⟩ := hM
    have hpos : 0 < 3 ^ r * Mk k := Nat.mul_pos (by positivity) (Mk_pos k)
    have hle : 3 ^ r * Mk k ≤ n := by
      calc 3 ^ r * Mk k ≤ 3 ^ r * (621 * 3 ^ (4 * k)) := Nat.mul_le_mul_left _ (Mk_le k)
        _ = 621 * 3 ^ (r + 4 * k) := by rw [pow_add]; ring
        _ ≤ 621 * 3 ^ Y := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hrk)
        _ ≤ n := hY'
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨hpos, hle⟩, r, k, rfl⟩
  rw [← card_image_of_injective P pow_mul_Mk_injective]
  exact card_le_card hsub

/-- Two-sided real estimate: `L² - 14 L ≤ 8 · LC(X) ≤ L² + 6 L + 23` with `L = log₃ X`. -/
lemma LC_bounds (X : ℝ) (hX : 1 ≤ X) :
    Real.logb 3 X ^ 2 - 14 * Real.logb 3 X ≤ 8 * (LC X : ℝ) ∧
      8 * (LC X : ℝ) ≤ Real.logb 3 X ^ 2 + 6 * Real.logb 3 X + 23 := by
  set n := ⌊X⌋₊ with hn
  set L := Real.logb 3 X with hL
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hX
  have hnX : (n : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXn : X < n + 1 := Nat.lt_floor_add_one X
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hX
  have h3 : (1 : ℝ) < 3 := by norm_num
  constructor
  · -- lower bound
    by_cases hL7 : L < 7
    · have : L ^ 2 - 14 * L ≤ 0 := by nlinarith
      have : (0 : ℝ) ≤ 8 * (LC X : ℝ) := by positivity
      linarith
    · push_neg at hL7
      -- then `X ≥ 3^7`, so `n ≥ 621`
      have hX7 : (3 : ℝ) ^ (7 : ℕ) ≤ X := by
        have := (Real.le_logb_iff_rpow_le h3 (by linarith)).1 hL7
        simpa using this
      have hn621 : 621 ≤ n := by
        have : (621 : ℝ) < n + 1 := by norm_num at hX7; linarith
        exact_mod_cast (show (620 : ℝ) < n by linarith)
      set Y := Nat.log 3 (n / 621)
      have hY : n / 621 < 3 ^ (Y + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hnY : n + 1 ≤ 621 * 3 ^ (Y + 1) := by
        have := (Nat.div_lt_iff_lt_mul (by norm_num)).1 hY; linarith
      -- `X < 3^(Y+7)`, so `L < Y + 7`
      have hXY : X < (3 : ℝ) ^ ((Y : ℝ) + 7) := by
        have e : (3 : ℝ) ^ ((Y : ℝ) + 7) = 729 * 3 ^ (Y + 1) := by
          rw [show ((Y : ℝ) + 7) = ((Y + 7 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          rw [show Y + 7 = (Y + 1) + 6 by ring, pow_add]; norm_num; ring
        rw [e]
        have : ((n + 1 : ℕ) : ℝ) ≤ ((621 * 3 ^ (Y + 1) : ℕ) : ℝ) := by exact_mod_cast hnY
        push_cast at this
        have hp : (0 : ℝ) < 3 ^ (Y + 1) := by positivity
        linarith
      have hLY : L < Y + 7 := (Real.logb_lt_iff_lt_rpow h3 (by linarith)).2 hXY
      have hG := (G_bounds Y).1
      have hc : G Y ≤ cnt Lift n := le_cnt_Lift n hn621
      have h8 : ((Y : ℝ)) ^ 2 ≤ 8 * (LC X : ℝ) := by
        have : Y ^ 2 ≤ 8 * LC X := hG.trans (by unfold LC; rw [← hn]; omega)
        exact_mod_cast this
      nlinarith
  · -- upper bound
    set Y := Nat.log 3 (n / 601)
    have hYL : (Y : ℝ) ≤ L := by
      by_cases h0 : n / 601 = 0
      · simp [Y, h0, hL0]
      · have hp : 3 ^ Y ≤ n / 601 := Nat.pow_log_le_self 3 h0
        have hp' : 3 ^ Y ≤ n := hp.trans (Nat.div_le_self _ _)
        have : (3 : ℝ) ^ (Y : ℝ) ≤ X := by
          rw [Real.rpow_natCast]; exact (by exact_mod_cast hp' : ((3 ^ Y : ℕ) : ℝ) ≤ n).trans hnX
            |> fun h => by simpa using h
        exact (Real.le_logb_iff_rpow_le h3 (by linarith)).2 this
    have hG := (G_bounds Y).2
    have hc : cnt Lift n ≤ G Y := cnt_Lift_le n
    have h8 : 8 * (LC X : ℝ) ≤ (Y : ℝ) ^ 2 + 6 * Y + 23 := by
      have : 8 * LC X ≤ Y ^ 2 + 6 * Y + 23 := (by unfold LC; rw [← hn]; omega : 8 * LC X ≤ 8 * G Y).trans hG
      exact_mod_cast this
    have hY0 : (0 : ℝ) ≤ Y := by positivity
    nlinarith

/-- **Corollary 5.3 (counting part).** The number of distinct multipliers `3^r M_k` up to `X` is
`(log₃ X)² / 8 + O(log 2X)`, uniformly for `X ≥ 1`. -/
theorem LC_asymptotic : ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    |(LC X : ℝ) - Real.logb 3 X ^ 2 / 8| ≤ C * Real.log (2 * X) := by
  refine ⟨2 / Real.log 3 + 3 / Real.log 2, fun X hX => ?_⟩
  obtain ⟨h1, h2⟩ := LC_bounds X hX
  set L := Real.logb 3 X
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hX
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2X : Real.log 2 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) (by linarith)
  have hlogX : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hab : |(LC X : ℝ) - L ^ 2 / 8| ≤ 2 * L + 3 := by
    rw [abs_le]; constructor <;> nlinarith
  have hLle : L ≤ Real.log (2 * X) / Real.log 3 := by
    show Real.log X / Real.log 3 ≤ _; exact div_le_div_of_nonneg_right hlogX hl3.le
  have h1le : (1 : ℝ) ≤ Real.log (2 * X) / Real.log 2 := by
    rw [le_div_iff₀ hl2]; linarith
  calc |(LC X : ℝ) - L ^ 2 / 8| ≤ 2 * L + 3 := hab
    _ ≤ 2 * (Real.log (2 * X) / Real.log 3) + 3 * (Real.log (2 * X) / Real.log 2) := by
        nlinarith
    _ = (2 / Real.log 3 + 3 / Real.log 2) * Real.log (2 * X) := by ring

/-- **Corollary 5.3 (membership part)**, restated: every element of `Lift` lies in
`F ∩ (H \ V)`. -/
theorem Lift_subset (M : ℕ) (hM : M ∈ Lift) : M ∈ F ∧ M ∈ Hset ∧ M ∉ V := by
  obtain ⟨r, k, rfl⟩ := hM
  exact pow_mul_Mk_mem r k

end TernaryQuotients
