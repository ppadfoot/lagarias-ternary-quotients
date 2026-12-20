import Weight
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Each interval (q, 3q] costs at most two in harmonic weight.
The four sieve losses and the packing term are then bounded by a
fixed degree-twelve polynomial times the geometric weight 2⁻ᵐ.
-/
namespace Cantor
open Finset

private theorem harmonic_block (q : ℕ) (hq : 0 < q) :
    (∑ i ∈ Ioc q (3*q), (i : ℝ)⁻¹) ≤ 2 := by
  calc
    _ ≤ ∑ _i ∈ Ioc q (3*q), (q : ℝ)⁻¹ := by
      refine sum_le_sum fun i hi => inv_anti₀ (by positivity) ?_
      exact_mod_cast (mem_Ioc.mp hi).1.le
    _ = 2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 3*q-q = 2*q by omega]
      push_cast
      field_simp

theorem harmonic_three_pow (N : ℕ) : (harmonic (3^N) : ℝ) ≤ 1 + 2*(N:ℝ) := by
  rw [harmonic_real, show (1:ℕ) = Nat.succ 0 by rfl, Nat.Icc_succ_left]
  induction N with
  | zero => norm_num [show Ioc (0 : ℕ) 1 = {1} by decide]
  | succ k ih =>
    rw [pow_succ', ← sum_Ioc_consecutive _ (Nat.zero_le (3^k)) (by omega)]
    push_cast
    linarith only [ih,harmonic_block (3^k) (by positivity)]

theorem harmonic_shell (m : ℕ) : (harmonic (3^(3*m^4)) : ℝ) ≤ 1 + 6*(m:ℝ)^4 := by
  apply (harmonic_three_pow (3*m^4)).trans
  push_cast
  exact le_of_eq (by ring)


private theorem dominate (m : ℕ) (hm : 200 ≤ m) :
    4623 * (m:ℝ)^12 ≤ (3/2:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (200:ℝ) ≤ m := by exact_mod_cast hm
    have r : (m:ℝ)+1 ≤ (101/100)*m := by linarith
    rw [Nat.cast_succ, pow_succ (n:=m)]
    calc
      _ ≤ 4623 * ((101/100:ℝ)*m)^12 := by gcongr
      _ = 4623 * (m:ℝ)^12 * (101/100:ℝ)^12 := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by positivity) (by positivity)

/-- Each shell loss fits exactly into the gap between consecutive
terms of a single geometric majorant. -/
theorem geometric_error (m : ℕ) (hm : 200 ≤ m) :
    let H := (harmonic (3^(3*m^4)) : ℝ)
    H^2/2^m + 2*H/3^(5*m) + H^3/3^(5*m) + 162*H/3^m + (1/2:ℝ)^m ≤
      (3/4:ℝ)^m / 3 := by
  have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let H := (harmonic (3^(3*m^4)) : ℝ)
  let A := 1 + 6*(m:ℝ)^4
  have hH : 0 ≤ H := harmonic_pos_real _
  have hA : 0 ≤ A := by unfold A; positivity
  have h : H ≤ A := harmonic_shell m
  have y : (2:ℝ)^m ≤ 3^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have z : (2:ℝ)^m ≤ 3^(5*m) := y.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ A^2/2^m + 2*A/2^m + A^3/2^m + 162*A/2^m + (1/2:ℝ)^m := by
      gcongr
    _ = (167 + 1014*(m:ℝ)^4 + 144*(m:ℝ)^8 + 216*(m:ℝ)^12)/2^m := by
      unfold A
      rw [div_pow,one_pow]
      ring
    _ ≤ 1541 * (m:ℝ)^12 / 2^m := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [one_le_pow₀ (n:=12) one, pow_le_pow_right₀ one (by decide : 4 ≤ 12),
        pow_le_pow_right₀ one (by decide : 8 ≤ 12)]
    _ ≤ (3/4:ℝ)^m / 3 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      rw [← mul_pow,show (3:ℝ)/4*2 = 3/2 by norm_num]
      linarith only [dominate m hm]

end Cantor
