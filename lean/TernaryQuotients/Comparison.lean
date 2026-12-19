import TernaryQuotients.Counting
import TernaryQuotients.FamilyDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Section 3.4: comparison with positive dimension (conditional)

`MH X = #(H ∩ [1, X])` with `H = {M : dim_H C(1, M) > 0}`.  The paper uses, for this comparison
only, the asymptotic `M_H(X) = X/2 + o(X)` of [Density, Theorem 14.8], which is an external
result and is **not** formalized here: we take it as an explicit hypothesis `hMH`.  Under that
hypothesis we derive the three displayed consequences of Section 3.4.
-/

namespace TernaryQuotients

open Filter Topology

/-- `M_H(X) = #(H ∩ [1, X])`. -/
noncomputable def MH (X : ℝ) : ℕ := cnt Hset ⌊X⌋₊

lemma cnt_subset {s t : Set ℕ} (h : s ⊆ t) (n : ℕ) : cnt s n ≤ cnt t n := by
  classical
  unfold cnt
  exact Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)

lemma MC_le_MH (X : ℝ) : MC X ≤ MH X := cnt_subset V_subset_H _

/-- The error term `(log₃ X + 2)² / X` tends to `0`. -/
lemma small_tendsto : Tendsto (fun X : ℝ => (Real.logb 3 X + 2) ^ 2 / X) atTop (𝓝 0) := by
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h0 : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsum := ((h2.const_mul (1 / Real.log 3 ^ 2)).add (h1.const_mul (4 / Real.log 3))).add
    (h0.const_mul 4)
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' (eventually_atTop.2 ⟨1, fun X hX => ?_⟩)
  have hX : X ≠ 0 := by positivity
  simp only [Real.logb, one_mul, add_zero, pow_one]
  field_simp
  ring

lemma ratio_le_small {X : ℝ} (hX : 1 ≤ X) :
    ratio X ≤ 5 / 12 + (Real.logb 3 X + 2) ^ 2 / X := by
  unfold ratio
  have := MC_upper X hX
  rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

lemma MH_div_le_one {X : ℝ} (hX : 1 ≤ X) : (MH X : ℝ) / X ≤ 1 := by
  rw [div_le_one (by linarith)]
  have h1 : MH X ≤ ⌊X⌋₊ := cnt_le _ _
  have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have : (MH X : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h1
  linarith

/-- **Section 3.4, first display.** Assuming `M_H(X) = X/2 + o(X)`,
`liminf (M_H(X) - M_C(X)) / X ≥ 1/12`. -/
theorem comparison_liminf (hMH : Tendsto (fun X => (MH X : ℝ) / X) atTop (𝓝 (1 / 2))) :
    1 / 12 ≤ liminf (fun X => ((MH X : ℝ) - MC X) / X) atTop := by
  set u : ℝ → ℝ := fun X => (MH X : ℝ) / X - 5 / 12 - (Real.logb 3 X + 2) ^ 2 / X
  have hu : Tendsto u atTop (𝓝 (1 / 12)) := by
    have := (hMH.sub_const (5 / 12)).sub small_tendsto
    convert this using 2; norm_num
  rw [← hu.liminf_eq]
  refine liminf_le_liminf ?_ hu.isBoundedUnder_ge ?_
  · refine eventually_atTop.2 ⟨1, fun X hX => ?_⟩
    have := ratio_le_small hX
    simp only [u, ratio] at this ⊢
    rw [sub_div]; linarith
  · refine IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of_eventually_le (a := 1) ?_)
    refine eventually_atTop.2 ⟨1, fun X hX => ?_⟩
    have h1 := MH_div_le_one hX
    have h2 : (0 : ℝ) ≤ MC X / X := div_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [sub_div]; linarith

lemma MC_two_pow_le (k : ℕ) : (MC (2 * 3 ^ k) : ℝ) ≤ 5 / 16 * (2 * 3 ^ k) + ((k : ℝ) + 2) ^ 2 := by
  have hQ : (0 : ℝ) < 3 ^ k := by positivity
  have h := MC_add_SF_envelope (X := 2 * 3 ^ k) (k := k) le_rfl (by linarith)
  have he : envelope (2 * 3 ^ k / 3 ^ k) = 5 / 16 := by
    rw [mul_div_cancel_right₀ _ hQ.ne', envelope, if_pos (by norm_num)]; norm_num
  rw [he, abs_le] at h
  push_cast at h
  have : (0 : ℝ) ≤ SF (2 * 3 ^ k) := Nat.cast_nonneg _
  linarith [h.2]

/-- **Section 3.4, second display.** Assuming `M_H(X) = X/2 + o(X)`,
`liminf_k (M_H(2·3^k) - M_C(2·3^k)) / (2·3^k) ≥ 3/16`. -/
theorem comparison_liminf_two_pow (hMH : Tendsto (fun X => (MH X : ℝ) / X) atTop (𝓝 (1 / 2))) :
    3 / 16 ≤ liminf (fun k : ℕ => ((MH (2 * 3 ^ k) : ℝ) - MC (2 * 3 ^ k)) / (2 * 3 ^ k)) atTop := by
  have hx : Tendsto (fun k : ℕ => (2 : ℝ) * 3 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop (by norm_num)
  set u : ℕ → ℝ := fun k => (MH (2 * 3 ^ k) : ℝ) / (2 * 3 ^ k) - 5 / 16 -
    (Real.logb 3 (2 * 3 ^ k) + 2) ^ 2 / (2 * 3 ^ k)
  have hu : Tendsto u atTop (𝓝 (3 / 16)) := by
    have h := ((hMH.comp hx).sub_const (5 / 16)).sub (small_tendsto.comp hx)
    rw [show (3 : ℝ) / 16 = 1 / 2 - 5 / 16 - 0 by norm_num]
    exact h
  rw [← hu.liminf_eq]
  refine liminf_le_liminf ?_ hu.isBoundedUnder_ge ?_
  · refine Eventually.of_forall (fun k => ?_)
    have hQ : (0 : ℝ) < 2 * 3 ^ k := by positivity
    have hk : (k : ℝ) ≤ Real.logb 3 (2 * 3 ^ k) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hQ, Real.rpow_natCast]
      linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
    have hk2 : ((k : ℝ) + 2) ^ 2 ≤ (Real.logb 3 (2 * 3 ^ k) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ k + 2 := by positivity
      nlinarith
    have hMC := MC_two_pow_le k
    have hdiv : (MC (2 * 3 ^ k) : ℝ) / (2 * 3 ^ k) ≤
        5 / 16 + (Real.logb 3 (2 * 3 ^ k) + 2) ^ 2 / (2 * 3 ^ k) := by
      rw [div_le_iff₀ hQ, add_mul, div_mul_cancel₀ _ hQ.ne']; linarith
    simp only [u]
    rw [sub_div]; linarith
  · refine IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of_eventually_le (a := 1) ?_)
    refine Eventually.of_forall (fun k => ?_)
    have hX : (1 : ℝ) ≤ 2 * 3 ^ k := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := k); linarith
    have h1 := MH_div_le_one hX
    have h2 : (0 : ℝ) ≤ MC (2 * 3 ^ k) / (2 * 3 ^ k) := div_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [sub_div]; linarith

/-- `M_C / M_H`. -/
noncomputable def ratioH (X : ℝ) : ℝ := (MC X : ℝ) / MH X

/-- **Section 3.4:** `M_C(X)/M_H(X) = 2 f(X) + o(1)` under the density hypothesis. -/
theorem ratioH_sub_tendsto (hMH : Tendsto (fun X => (MH X : ℝ) / X) atTop (𝓝 (1 / 2))) :
    Tendsto (fun X => ratioH X - 2 * ratio X) atTop (𝓝 0) := by
  have hinv : Tendsto (fun X => X / (MH X : ℝ)) atTop (𝓝 2) := by
    have := hMH.inv₀ (by norm_num)
    norm_num at this
    refine this.congr (fun X => ?_)
    simp
  have h0 : Tendsto (fun X => X / (MH X : ℝ) - 2) atTop (𝓝 0) := by
    simpa using hinv.sub_const 2
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ ratio) :=
    isBoundedUnder_of_eventually_le (a := 1) (eventually_atTop.2 ⟨1, fun X hX => by
      simp only [Function.comp, Real.norm_eq_abs]
      rw [abs_of_nonneg (ratio_nonneg (by linarith))]; exact ratio_le_one hX⟩)
  have := h0.zero_mul_isBoundedUnder_le hb
  refine this.congr' (eventually_atTop.2 ⟨1, fun X hX => ?_⟩)
  have hX : X ≠ 0 := by positivity
  simp only [ratioH, ratio]
  by_cases hM : (MH X : ℝ) = 0
  · have : (MC X : ℝ) = 0 := by
      have := MC_le_MH X
      have h0 : MH X = 0 := by exact_mod_cast hM
      have : MC X = 0 := by omega
      exact_mod_cast this
    simp [hM, this]
  · field_simp

lemma ratioH_nonneg (X : ℝ) : 0 ≤ ratioH X := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma ratioH_le_one (X : ℝ) : ratioH X ≤ 1 := by
  unfold ratioH
  by_cases hM : (MH X : ℝ) = 0
  · simp [hM]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hM))]
    exact_mod_cast MC_le_MH X

/-- **Section 3.4:** among multipliers of positive dimension, the proportion admitting a finite
witness oscillates by at least `1/6` (under the density hypothesis). -/
theorem ratioH_oscillation (hMH : Tendsto (fun X => (MH X : ℝ) / X) atTop (𝓝 (1 / 2))) :
    1 / 6 ≤ limsup ratioH atTop - liminf ratioH atTop := by
  have hbA : IsBoundedUnder (· ≤ ·) atTop ratioH :=
    isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall ratioH_le_one)
  have hbB : IsBoundedUnder (· ≥ ·) atTop ratioH :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall ratioH_nonneg)
  by_contra hcon
  push_neg at hcon
  set a := limsup ratioH atTop
  set b := liminf ratioH atTop
  set ε := (1 / 6 - (a - b)) / 5 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hup : ∀ᶠ X in atTop, ratioH X < a + ε := eventually_lt_of_limsup_lt (by linarith) hbA
  have hdown : ∀ᶠ X in atTop, b - ε < ratioH X := eventually_lt_of_lt_liminf (by linarith) hbB
  have hclose : ∀ᶠ X in atTop, |ratioH X - 2 * ratio X| < ε := by
    have := (ratioH_sub_tendsto hMH).eventually (Metric.ball_mem_nhds 0 hεpos)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 ((hup.and hdown).and hclose)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, X₀ ≤ (3 : ℝ) ^ k ∧ 1 ≤ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X₀ (by norm_num : (1 : ℝ) < 3)
    refine ⟨k + 1, ?_, by omega⟩
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
  have hQ : (0 : ℝ) < 3 ^ k := by positivity
  have h1 := hX₀ (3 / 2 * 3 ^ k) (by nlinarith [hk.1])
  have h2 := hX₀ (3 ^ k) hk.1
  have h3 := hX₀ (2 * 3 ^ k) (by nlinarith [hk.1])
  have hid := three_point_identity k
  have hge : 1 / 12 ≤ ((3 : ℝ) ^ k + 2 * k - 1) / (12 * 3 ^ k) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk.2
    nlinarith
  obtain ⟨⟨h1a, -⟩, h1c⟩ := h1
  obtain ⟨⟨-, h2b⟩, h2c⟩ := h2
  obtain ⟨⟨-, h3b⟩, h3c⟩ := h3
  rw [abs_lt] at h1c h2c h3c
  linarith [h1c.1, h1c.2, h2c.1, h2c.2, h3c.1, h3c.2]

end TernaryQuotients
