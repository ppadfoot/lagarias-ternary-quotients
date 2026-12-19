import TernaryQuotients.Comparison

/-!
# Section 3.2 / Section 8: the envelope `G(t)` and the limits `5/16`, `5/12`

* Unconditionally, `liminf f ≤ G(2) = 5/16` (along `X = 2·3^k`) and `limsup f ≤ 5/12`.
* Section 8: *if* `S(X) = #(F ∩ [1, X]) = o(X)`, then `liminf f = 5/16` and `limsup f = 5/12`.
-/

namespace TernaryQuotients

open Filter Topology

lemma envelope_ge {t : ℝ} (h2 : 2 ≤ t) (h6 : t ≤ 6) : 5 / 16 ≤ envelope t := by
  unfold envelope
  split_ifs with h
  · have : 3 / (8 * t) ≤ 3 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · rw [le_div_iff₀ (by linarith)]; linarith

lemma envelope_nine_halves : envelope (9 / 2) = 5 / 12 := by
  unfold envelope; rw [if_pos le_rfl]; norm_num

lemma exists_scale {X : ℝ} (hX : 2 ≤ X) : ∃ k : ℕ, 2 * (3 : ℝ) ^ k ≤ X ∧ X < 6 * 3 ^ k := by
  set m := ⌊X / 2⌋₊
  have hm1 : 1 ≤ m := Nat.one_le_floor_iff _ |>.2 (by linarith)
  refine ⟨Nat.log 3 m, ?_, ?_⟩
  · have h1 : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 (by omega)
    have h2 : (m : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
    have : ((3 ^ Nat.log 3 m : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    push_cast at this; linarith
  · have h1 : m < 3 ^ (Nat.log 3 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2 : X / 2 < m + 1 := Nat.lt_floor_add_one _
    have : ((m + 1 : ℕ) : ℝ) ≤ ((3 ^ (Nat.log 3 m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; rw [pow_succ] at this; linarith

lemma ratio_bdd_isCobounded_le : IsCoboundedUnder (· ≤ ·) atTop ratio :=
  ratio_bdd_below.isCoboundedUnder_le

/-- Unconditionally, `limsup f ≤ max G = 5/12`. -/
theorem limsup_ratio_le : limsup ratio atTop ≤ 5 / 12 := by
  have hu : Tendsto (fun X => 5 / 12 + (Real.logb 3 X + 2) ^ 2 / X) atTop (𝓝 (5 / 12)) := by
    simpa using small_tendsto.const_add (5 / 12)
  rw [← hu.limsup_eq]
  exact limsup_le_limsup (eventually_atTop.2 ⟨1, fun X hX => ratio_le_small hX⟩)
    ratio_bdd_isCobounded_le hu.isBoundedUnder_le

lemma ratio_two_pow_le (k : ℕ) :
    ratio (2 * 3 ^ k) ≤ 5 / 16 + (Real.logb 3 (2 * 3 ^ k) + 2) ^ 2 / (2 * 3 ^ k) := by
  have hQ : (0 : ℝ) < 2 * 3 ^ k := by positivity
  have hk : (k : ℝ) ≤ Real.logb 3 (2 * 3 ^ k) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hQ, Real.rpow_natCast]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
  have hk2 : ((k : ℝ) + 2) ^ 2 ≤ (Real.logb 3 (2 * 3 ^ k) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ k + 2 := by positivity
    nlinarith
  have hMC := MC_two_pow_le k
  unfold ratio
  rw [div_le_iff₀ hQ, add_mul, div_mul_cancel₀ _ hQ.ne']; linarith

/-- Unconditionally, `liminf f ≤ G(2) = 5/16` (along `X = 2·3^k`). -/
theorem liminf_ratio_le : liminf ratio atTop ≤ 5 / 16 := by
  have hx : Tendsto (fun k : ℕ => (2 : ℝ) * 3 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop (by norm_num)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hsm := (small_tendsto.comp hx).eventually (gt_mem_nhds hε)
  refine liminf_le_of_frequently_le ?_ ratio_bdd_below
  refine hx.frequently (Eventually.frequently ?_)
  filter_upwards [hsm] with k hk
  have := ratio_two_pow_le k
  simp only [Function.comp] at hk
  linarith

/-- **Section 8.** If `S(X) = o(X)`, the lower and upper limits of `f = M_C(X)/X` are exactly
`5/16` and `5/12`. -/
theorem limits_of_S_small (hS : Tendsto (fun X => (SF X : ℝ) / X) atTop (𝓝 0)) :
    liminf ratio atTop = 5 / 16 ∧ limsup ratio atTop = 5 / 12 := by
  -- the lower bound `f(X) ≥ G(t) - S(X)/X - O(log² X / X) ≥ 5/16 - o(1)`
  have hlow : ∀ X : ℝ, 2 ≤ X →
      5 / 16 - (SF X : ℝ) / X - (Real.logb 3 X + 2) ^ 2 / X ≤ ratio X := by
    intro X hX
    obtain ⟨k, hk1, hk2⟩ := exists_scale hX
    have hQ : (0 : ℝ) < 3 ^ k := by positivity
    have hX0 : 0 < X := by linarith
    have h := MC_add_SF_envelope hk1 hk2
    have hG : 5 / 16 ≤ envelope (X / 3 ^ k) := envelope_ge
      (by rw [le_div_iff₀ hQ]; linarith) (by rw [div_le_iff₀ hQ]; linarith)
    have hkL : (k : ℝ) ≤ Real.logb 3 X := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hX0, Real.rpow_natCast]; linarith
    have hk2' : ((k : ℝ) + 2) ^ 2 ≤ (Real.logb 3 X + 2) ^ 2 := by
      have : (0 : ℝ) ≤ k + 2 := by positivity
      nlinarith
    rw [abs_le] at h
    push_cast at h
    have hmain : 5 / 16 * X - (SF X : ℝ) - (Real.logb 3 X + 2) ^ 2 ≤ MC X := by nlinarith
    unfold ratio
    rw [le_div_iff₀ hX0, sub_mul, sub_mul, div_mul_cancel₀ _ hX0.ne', div_mul_cancel₀ _ hX0.ne']
    linarith
  have hu : Tendsto (fun X => 5 / 16 - (SF X : ℝ) / X - (Real.logb 3 X + 2) ^ 2 / X) atTop
      (𝓝 (5 / 16)) := by
    simpa using ((hS.const_sub (5 / 16)).sub small_tendsto)
  have hlim : 5 / 16 ≤ liminf ratio atTop := by
    rw [← hu.liminf_eq]
    exact liminf_le_liminf (eventually_atTop.2 ⟨2, hlow⟩) hu.isBoundedUnder_ge
      ratio_bdd_above.isCoboundedUnder_ge
  -- the upper limit is attained along `X = (9/2)·3^k`
  have hx : Tendsto (fun k : ℕ => (9 / 2 : ℝ) * 3 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop (by norm_num)
  have hup : 5 / 12 ≤ limsup ratio atTop := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [← sub_le_iff_le_add]
    refine le_limsup_of_frequently_le ?_ ratio_bdd_above
    refine hx.frequently (Eventually.frequently ?_)
    have h1 := (small_tendsto.comp hx).eventually (gt_mem_nhds (half_pos hε))
    have h2 := (hS.comp hx).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1, h2] with k hk1 hk2
    simp only [Function.comp] at hk1 hk2
    set X := (9 / 2 : ℝ) * 3 ^ k with hXdef
    have hQ : (0 : ℝ) < 3 ^ k := by positivity
    have hX0 : 0 < X := by positivity
    have h := MC_add_SF_envelope (X := X) (k := k) (by rw [hXdef]; linarith)
      (by rw [hXdef]; linarith)
    have he : envelope (X / 3 ^ k) = 5 / 12 := by
      rw [hXdef, mul_div_cancel_right₀ _ hQ.ne', envelope_nine_halves]
    have hkL : (k : ℝ) ≤ Real.logb 3 X := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hX0, Real.rpow_natCast, hXdef]; linarith
    have hk2' : ((k : ℝ) + 2) ^ 2 ≤ (Real.logb 3 X + 2) ^ 2 := by
      have : (0 : ℝ) ≤ k + 2 := by positivity
      nlinarith
    rw [he, abs_le] at h
    push_cast at h
    have hmain : 5 / 12 * X - (SF X : ℝ) - (Real.logb 3 X + 2) ^ 2 ≤ MC X := by nlinarith
    have : 5 / 12 - (SF X : ℝ) / X - (Real.logb 3 X + 2) ^ 2 / X ≤ ratio X := by
      unfold ratio
      rw [le_div_iff₀ hX0, sub_mul, sub_mul, div_mul_cancel₀ _ hX0.ne',
        div_mul_cancel₀ _ hX0.ne']
      linarith
    linarith
  exact ⟨le_antisymm liminf_ratio_le hlim, le_antisymm limsup_ratio_le hup⟩

end TernaryQuotients
