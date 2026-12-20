import MetricBase
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A uniform lower bound for unequal return lengths, with equality criterion. -/
noncomputable section
namespace Cantor.Walk
open scoped NNReal

private def decay (x : ℝ) : ℝ := (1/3:ℝ)^x

private theorem anti_decay : StrictAnti decay :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h

private theorem cost_eq {a b : ℕ} {s : ℝ≥0} (hs : Root a b s) :
    decay (s*a) + decay (s*b) = 1 := by
  unfold decay
  rw [mul_comm (s:ℝ), mul_comm (s:ℝ), Real.rpow_natCast_mul (by norm_num),
      Real.rpow_natCast_mul (by norm_num)]
  exact hs.2

/-- Uniqueness for the two prescribed positive lengths. -/
theorem root_unique {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ∃! s, Root a b s := by
  obtain ⟨s,hs⟩ := root_exists ha hb
  refine ⟨s,hs,?_⟩
  intro u hu
  have anti : StrictAnti (fun x : ℝ => decay (x*a) + decay (x*b)) :=
    fun _ _ h => add_lt_add (anti_decay (mul_lt_mul_of_pos_right h (by positivity)))
      (anti_decay (mul_lt_mul_of_pos_right h (by positivity)))
  exact NNReal.coe_injective (anti.injective ((cost_eq hu).trans (cost_eq hs).symm))

private theorem compare_root {a b : ℕ} {u s : ℝ≥0} (hu : Root 1 4 u)
    (hs : Root a b s) (ha : 0 < a) (hb : b ≤ 4*a) :
    (u:ℝ)/a ≤ s ∧ ((s:ℝ) = (u:ℝ)/a ↔ b = 4*a) := by
  let f := fun t : ℝ => decay t + decay (t*4)
  have ant : StrictAnti f :=
    fun _ _ h => add_lt_add (anti_decay h)
      (anti_decay (mul_lt_mul_of_pos_right h (by norm_num)))
  have eu : f u = 1 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, f] using cost_eq hu
  have es := cost_eq hs
  have hp := NNReal.coe_pos.mpr hs.1
  have cp : 0 < (a:ℝ) := by exact_mod_cast ha
  have rel : (s:ℝ) * b ≤ s * a * 4 := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact_mod_cast (show b ≤ a * 4 by omega)
  constructor
  · rw [div_le_iff₀ cp, ← ant.le_iff_le, eu, ← es]
    exact add_le_add le_rfl (anti_decay.antitone rel)
  · rw [eq_div_iff cp.ne', ← ant.injective.eq_iff, eu, ← es]
    unfold f
    rw [add_right_inj,anti_decay.injective.eq_iff,mul_assoc,mul_right_inj' hp.ne']
    constructor
    · intro e
      have : a * 4 = b := by exact_mod_cast e
      omega
    · intro e
      exact_mod_cast (show a * 4 = b by omega)

/-- The root of the equation with lengths 1 and 4 supplies the sharp
uniform constant. Equality occurs at the first member only. -/
theorem constant_bound :
    ∃ θ : ℝ, 1 < θ ∧ θ^4 - θ^3 - 1 = 0 ∧
      ∀ (k : ℕ) (s : ℝ≥0), Root (4*k+3) (if k=0 then 12 else 12*k+6) s →
        Real.logb 3 θ / (4*(k:ℝ)+3) ≤ (s:ℝ) ∧
        ((s:ℝ) = Real.logb 3 θ / (4*(k:ℝ)+3) ↔ k=0) := by
  obtain ⟨u,hu⟩ := root_exists (a:=1) (b:=4) (by decide) (by decide)
  let θ := (3:ℝ)^(u:ℝ)
  have hθ : 1 < θ := Real.one_lt_rpow (by norm_num) (NNReal.coe_pos.mpr hu.1)
  have et : Real.logb 3 θ = (u:ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
  refine ⟨θ,hθ,?_,?_⟩
  · have key : θ⁻¹ + (θ⁻¹)^4 = 1 := by
      have e := hu.2
      rw [pow_one, one_div, inv_pow, Real.inv_rpow (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_natCast_mul (by norm_num),
          mul_comm (↑(4:ℕ):ℝ),Real.rpow_mul_natCast (by norm_num),← inv_pow] at e
      exact e
    have hp : θ ≠ 0 := by linarith
    field_simp at key
    apply mul_left_cancel₀ hp
    linarith only [key]
  · intro k s hs
    rw [et]
    have c := compare_root hu hs (by omega) (by split <;> omega)
    rw [show (↑(4*k+3):ℝ) = 4*k+3 by push_cast; rfl] at c
    exact ⟨c.1,c.2.trans (by split <;> omega)⟩

end Cantor.Walk
