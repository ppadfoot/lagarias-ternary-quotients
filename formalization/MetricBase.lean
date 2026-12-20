import Content
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.PiNat

/-!
Digit space for the ternary intersection. The distance is literally
3^(-i) at the first differing index i. The wrapper keeps this metric
separate from any default topology on a function type.
-/
noncomputable section
namespace Cantor.Walk
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter

@[ext] structure Ternary where
  digit : Stream

namespace Ternary
open Classical in
def distance (x y : Ternary) : ℝ :=
  if x.digit ≠ y.digit then (1/3 : ℝ) ^ PiNat.firstDiff x.digit y.digit else 0

theorem distance_nonneg (x y : Ternary) : 0 ≤ distance x y := by
  unfold distance
  split <;> positivity

theorem distance_triangle (x y z : Ternary) :
    distance x z ≤ distance x y + distance y z := by
  by_cases e : x.digit = z.digit
  · rw [show distance x z = 0 by simp [distance,e]]
    exact add_nonneg (distance_nonneg _ _) (distance_nonneg _ _)
  by_cases a : x.digit = y.digit
  · rw [Ternary.ext a]
    exact le_add_of_nonneg_left (distance_nonneg _ _)
  by_cases b : y.digit = z.digit
  · rw [Ternary.ext b]
    exact le_add_of_nonneg_right (distance_nonneg _ _)
  have h := PiNat.min_firstDiff_le x.digit y.digit z.digit e
  have t := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) h
  simp only [distance,if_pos e,if_pos a,if_pos b]
  rcases le_total (PiNat.firstDiff x.digit y.digit) (PiNat.firstDiff y.digit z.digit) with hl | hl
  · rw [min_eq_left hl] at t
    exact t.trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right hl] at t
    exact t.trans (le_add_of_nonneg_left (by positivity))

instance : MetricSpace Ternary where
  dist := distance
  dist_self := by intro x; simp [distance]
  dist_comm := by
    intro x y
    by_cases h : x.digit = y.digit
    · rw [Ternary.ext h]
    · rw [distance, distance, if_pos h, if_pos (Ne.symm h), PiNat.firstDiff_comm]
  dist_triangle := distance_triangle
  eq_of_dist_eq_zero := by
    intro x y h
    apply Ternary.ext
    apply Classical.byContradiction
    intro he
    change distance x y = 0 at h
    rw [distance,if_pos he] at h
    exact (by positivity : 0 < (1/3:ℝ)^PiNat.firstDiff x.digit y.digit).ne' h

instance : MeasurableSpace Ternary := borel _
instance : BorelSpace Ternary := ⟨rfl⟩

theorem dist_split {x y : Ternary} {i : ℕ}
    (h : ∀ j, j < i → x.digit j = y.digit j) (hne : x.digit i ≠ y.digit i) :
    dist x y = (1/3:ℝ)^i := by
  have ne : x.digit ≠ y.digit := fun e => hne (congrFun e i)
  have e : PiNat.firstDiff x.digit y.digit = i := by
    apply le_antisymm
    · exact le_of_not_gt fun gt => hne (PiNat.apply_eq_of_lt_firstDiff gt)
    · exact le_of_not_gt fun lt => PiNat.apply_firstDiff_ne ne (h _ lt)
  change distance x y = _
  rw [distance, if_pos ne, e]
end Ternary

/-- Admissible inputs, with the ternary metric. -/
def Cset (M : ℕ) : Set Ternary := {x | Admitted M x.digit}

theorem dimH_zero_of_countable {M : ℕ} (h : CountableInputs M) :
    dimH (Cset M) = 0 := by
  apply dimH_countable
  obtain ⟨f,hf⟩ := h
  change Countable ↥(Cset M)
  let g : ↥(Cset M) → {u // Admitted M u} := fun x => ⟨x.val.digit,x.property⟩
  refine ⟨f ∘ g, ?_⟩
  intro x y he
  exact Subtype.ext (Ternary.ext (congrArg Subtype.val (hf _ _ he)))

/-- The parameter s is a nonnegative real root of the two-word equation. -/
def Root (a b : ℕ) (s : ℝ≥0) : Prop :=
  0 < s ∧ ((1/3:ℝ)^a)^(s:ℝ) + ((1/3:ℝ)^b)^(s:ℝ) = 1

theorem root_exists {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ∃ s, Root a b s := by
  let f := fun t : ℝ => ((1/3:ℝ)^a)^t + ((1/3:ℝ)^b)^t
  have fc : Continuous f :=
    (Real.continuous_const_rpow (by positivity : (1/3:ℝ)^a ≠ 0)).add
      (Real.continuous_const_rpow (by positivity : (1/3:ℝ)^b ≠ 0))
  have hz : f 0 = 2 := by norm_num [f]
  have ho : f 1 ≤ 1 := by
    have h (n : ℕ) (p : 0 < n) : (1/3:ℝ)^n ≤ 1/3 := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) (show 1 ≤ n from p)
    simp only [f,Real.rpow_one]
    linarith [h a ha, h b hb]
  obtain ⟨x, ⟨hx,_⟩, ex⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    fc.continuousOn (show (1:ℝ) ∈ Icc (f 1) (f 0) from ⟨ho,by norm_num [hz]⟩)
  refine ⟨⟨x,hx⟩,?_,ex⟩
  change (0:ℝ) < x
  exact lt_of_le_of_ne hx (fun e => by rw [← e,hz] at ex; norm_num at ex)

namespace PrefixTree
def rho : ℝ≥0∞ := ENNReal.ofReal (1/3)
theorem rho_pos : 0 < rho := ENNReal.ofReal_pos.mpr (by norm_num)
theorem rho_lt : rho < 1 := by
  simpa only [rho,ENNReal.ofReal_one] using
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr (by norm_num : (1/3:ℝ) < 1)

theorem root_cost {a b : ℕ} {s : ℝ≥0} (hs : Root a b s) :
    (rho^a)^(s:ℝ) + (rho^b)^(s:ℝ) = 1 := by
  rw [rho,← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) s.coe_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) s.coe_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity),hs.2,ENNReal.ofReal_one]

theorem tiny {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (rho^n)^(s:ℝ)) atTop (𝓝 0) := by
  have L := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one rho_lt
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (show (0:ℝ) < s from hs)] using
    ((ENNReal.continuous_rpow_const (y := (s:ℝ))).tendsto 0).comp L

end PrefixTree
end Cantor.Walk
