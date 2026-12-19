import TernaryQuotients.Dimension
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# `Σ` is the set of `3`-adic series with digits `0, 1`

`Sigma3` is defined through the residues modulo `3^n`.  Here we check that it is exactly the
set `Σ = {∑_{j ≥ 0} a_j 3^j : a_j ∈ {0, 1}} ⊂ ℤ₃` of the paper.
-/

namespace TernaryQuotients

open PadicInt Filter Topology Finset

lemma dvd_sub_val (n : ℕ) (x : ℤ_[3]) : (3 : ℤ_[3]) ^ n ∣ x - ((toZModPow n x).val : ℤ_[3]) := by
  have hy : x - ((toZModPow n x).val : ℤ_[3]) ∈ RingHom.ker (toZModPow (p := 3) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rwa [ker_toZModPow, Ideal.mem_span_singleton, three_cast] at hy

lemma norm_le_of_dvd {n : ℕ} {z : ℤ_[3]} (h : (3 : ℤ_[3]) ^ n ∣ z) : ‖z‖ ≤ (3 : ℝ)⁻¹ ^ n := by
  obtain ⟨y, rfl⟩ := h
  rw [norm_mul, TwoWord.norm_three_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

lemma norm_digit_term_le (a : ℕ → ℕ) (ha : ∀ j, a j ≤ 1) (j : ℕ) :
    ‖(a j : ℤ_[3]) * 3 ^ j‖ ≤ (3 : ℝ)⁻¹ ^ j := by
  rw [norm_mul, TwoWord.norm_three_pow]
  calc ‖(a j : ℤ_[3])‖ * (3 : ℝ)⁻¹ ^ j ≤ 1 * (3 : ℝ)⁻¹ ^ j :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
    _ = _ := one_mul _

lemma summable_digit_norm (a : ℕ → ℕ) (ha : ∀ j, a j ≤ 1) :
    Summable (fun j => ‖(a j : ℤ_[3]) * 3 ^ j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_digit_term_le a ha)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Partial sums of a `0/1` digit sequence lie in `𝒟` and below `3^N`. -/
lemma partial_mem_D (a : ℕ → ℕ) (ha : ∀ j, a j ≤ 1) (N : ℕ) :
    (∑ j ∈ range N, a j * 3 ^ j) ∈ D ∧ (∑ j ∈ range N, a j * 3 ^ j) < 3 ^ N := by
  induction N with
  | zero => simp [zero_mem_D]
  | succ N ih =>
    rw [sum_range_succ]
    have haD : a N ∈ D := by
      rcases (by have := ha N; omega : a N = 0 ∨ a N = 1) with h | h <;> rw [h]
      · exact zero_mem_D
      · exact one_mem_D
    refine ⟨?_, ?_⟩
    · rw [mul_comm (a N)]; exact concat_mem_D N ih.1 ih.2 haD
    · rw [pow_succ]; have := ha N; nlinarith [ih.2, pow_pos (by norm_num : 0 < 3) N]

/-- **`Σ` as a set of series.** `x ∈ Σ` iff `x = ∑ a_j 3^j` with all `a_j ∈ {0, 1}`. -/
theorem mem_Sigma3_iff_series (x : ℤ_[3]) :
    x ∈ Sigma3 ↔ ∃ a : ℕ → ℕ, (∀ j, a j ≤ 1) ∧ HasSum (fun j => (a j : ℤ_[3]) * 3 ^ j) x := by
  constructor
  · intro hx
    set v : ℕ → ℕ := fun n => (toZModPow n x).val with hv
    have hvlt : ∀ n, v n < 3 ^ n := fun n => ZMod.val_lt _
    have hvmod : ∀ n, v n = v (n + 1) % 3 ^ n := fun n =>
      toZModPow_val_of_dvd (Nat.le_succ n) (dvd_sub_val (n + 1) x)
    set a : ℕ → ℕ := fun j => v (j + 1) / 3 ^ j with ha
    have hadig : ∀ j, a j = tdig (v (j + 1)) j := by
      intro j
      have : v (j + 1) / 3 ^ j < 3 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact hvlt _
      simp only [ha, tdig, Nat.mod_eq_of_lt this]
    have ha1 : ∀ j, a j ≤ 1 := fun j => by rw [hadig]; exact hx (j + 1) j
    have hpart : ∀ N, ∑ j ∈ range N, a j * 3 ^ j = v N := by
      intro N
      induction N with
      | zero => have := hvlt 0; simp only [sum_range_zero, pow_zero] at this ⊢; omega
      | succ N ih =>
        rw [sum_range_succ, ih, hvmod N]
        have := Nat.mod_add_div (v (N + 1)) (3 ^ N)
        simp only [ha]; linarith [mul_comm (v (N + 1) / 3 ^ N) (3 ^ N)]
    refine ⟨a, ha1, (hasSum_iff_tendsto_nat_of_summable_norm (summable_digit_norm a ha1)).2 ?_⟩
    have hps : ∀ N, ∑ j ∈ range N, (a j : ℤ_[3]) * 3 ^ j = (v N : ℤ_[3]) := fun N => by
      rw [← hpart N]; push_cast; rfl
    simp_rw [hps]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 : ℝ)⁻¹ < 1))
    rw [norm_sub_rev]
    exact norm_le_of_dvd (dvd_sub_val N x)
  · rintro ⟨a, ha1, hs⟩
    apply mem_Sigma3_of_approx
    intro N
    refine ⟨∑ j ∈ range N, a j * 3 ^ j, N, (partial_mem_D a ha1 N).1, le_rfl, ?_⟩
    -- the tail `∑_{j ≥ N} a_j 3^j = 3^N ∑_j a_{j+N} 3^j`
    have htail := (hasSum_nat_add_iff' N).2 hs
    have hsumm : Summable (fun j => (a (j + N) : ℤ_[3]) * 3 ^ j) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => norm_digit_term_le (fun j => a (j + N)) (fun j => ha1 _) j)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    have h2 : HasSum (fun j => (a (j + N) : ℤ_[3]) * 3 ^ (j + N))
        (3 ^ N * ∑' j, (a (j + N) : ℤ_[3]) * 3 ^ j) := by
      have := hsumm.hasSum.mul_left (3 ^ N)
      refine this.congr_fun ?_
      intro j; ring
    refine ⟨∑' j, (a (j + N) : ℤ_[3]) * 3 ^ j, ?_⟩
    push_cast
    exact htail.unique h2

end TernaryQuotients
