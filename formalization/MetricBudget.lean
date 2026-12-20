import MetricBase
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Direct metric consequence of the integer covering inequality (4.1).
No assumption about an automaton is used in this implication.
-/
noncomputable section
namespace Cantor.Walk
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PrefixTree

/-- The integer cover test at the specified entry length and scale.
All sets of streams are allowed, including empty sets and singletons. -/
def Budget (E : Set Ternary) (l k : ℕ) : Prop :=
  ∀ (U : ℕ → Stream → Prop) (r : ℕ → ℕ),
    (∀ u, Ternary.mk u ∈ E → ∃ i, U i u) →
    (∀ i u v, U i u → U i v → ∀ j, j < l+k*r i → u j = v j) →
    ∃ N D : ℕ, (∀ i, i < N → r i ≤ D) ∧
      2^D ≤ sumTo (fun i => 2^(D-r i)) N

theorem content_iff_budget (M : ℕ) :
    PositiveContent M ↔ ∃ l k : ℕ, 0 < k ∧ Budget (Cset M) l k := Iff.rfl

namespace Budget

variable {E : Set Ternary} {l k : ℕ} {s : ℝ≥0}

/-- Cost at depth r+1. The extra block is responsible for the factor 1/2. -/
private def cost (l k : ℕ) (s : ℝ≥0) (r : ℕ) : ℝ≥0∞ :=
  (rho^(l+k*(r+1)))^(s:ℝ)

private theorem half_step (h : Root k k s) (n : ℕ) :
    (rho^(n+k))^(s:ℝ) * 2 = (rho^n)^(s:ℝ) := by
  rw [pow_add,ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg, mul_assoc,
    mul_two, root_cost h, mul_one]

private theorem at_depth (h : Root k k s) (l : ℕ) {r D : ℕ} (le : r ≤ D) :
    cost l k s D * 2^(D-r) = cost l k s r := by
  induction D, le using Nat.le_induction with
  | base => simp
  | succ D le ih =>
    rw [show D+1-r=D-r+1 by omega, pow_succ', ← mul_assoc]
    have w : cost l k s (D+1) * 2 = cost l k s D := by
      unfold cost
      rw [Nat.mul_succ k (D+1), ← Nat.add_assoc, half_step h]
    rw [w,ih]

private theorem finite_bound (h : Root k k s) (l : ℕ) {r : ℕ → ℕ} {D N : ℕ}
    (depth : ∀ i, i < N → r i ≤ D) (p : 2^D ≤ sumTo (fun i => 2^(D-r i)) N) :
    (rho^l)^(s:ℝ) / 2 ≤ ∑' i, cost l k s (r i) := by
  have sm (n : ℕ) : sumTo (fun i => 2^(D-r i)) n =
      ∑ i ∈ Finset.range n, 2^(D-r i) := by
    induction n with
    | zero => simp [sumTo]
    | succ n ih => rw [sumTo, Finset.sum_range_succ, ih]
  rw [sm] at p
  have cast : (2:ℝ≥0∞)^D ≤ ∑ i ∈ Finset.range N, (2:ℝ≥0∞)^(D-r i) := by
    exact_mod_cast p
  have hh : (rho^l)^(s:ℝ)/2 ≤ cost l k s 0 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num),cost,Nat.zero_add,Nat.mul_one,half_step h]
  refine hh.trans (le_trans ?_ (ENNReal.sum_le_tsum (Finset.range N)))
  have eq := at_depth h l (Nat.zero_le D)
  rw [Nat.sub_zero] at eq
  rw [← eq]
  apply le_trans (mul_le_mul_left' cast (cost l k s D))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => (at_depth h _ (depth i (Finset.mem_range.mp hi))).le

private theorem to_depth (hk : 0 < k) (hs : Root k k s)
    (U : Set Ternary) (hU : EMetric.diam U < rho^l)
    (ε : ℝ≥0∞) (hp : 0 < ε) :
    ∃ r : ℕ, (∀ u ∈ U, ∀ v ∈ U, ∀ j, j < l+k*r → u.digit j = v.digit j) ∧
      cost l k s r ≤ (⨆ _ : U.Nonempty, EMetric.diam U ^ (s:ℝ)) + ε := by
  classical
  let B := (⨆ _ : U.Nonempty, EMetric.diam U ^ (s:ℝ)) + ε
  have ex : ∃ r, cost l k s r ≤ B := by
    obtain ⟨r,hr⟩ := ((tiny hs.1).eventually (gt_mem_nhds hp)).exists
    have le : r ≤ l+k*(r+1) := by
      have := Nat.mul_le_mul_right (r+1) hk
      omega
    exact ⟨r, (ENNReal.rpow_le_rpow
      (pow_le_pow_of_le_one (zero_le _) rho_lt.le le) s.coe_nonneg).trans
      ((le_of_lt hr).trans le_add_self)⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  intro u hu v hv j hj
  by_cases e : u.digit = v.digit
  · rw [e]
  let i := PiNat.firstDiff u.digit v.digit
  have d : rho^i ≤ EMetric.diam U := by
    have t := EMetric.edist_le_diam_of_mem hu hv
    rw [edist_dist, Ternary.dist_split (fun j hj => PiNat.apply_eq_of_lt_firstDiff hj)
      (PiNat.apply_firstDiff_ne e),ENNReal.ofReal_pow (by norm_num)] at t
    exact t
  apply PiNat.apply_eq_of_lt_firstDiff
  apply lt_of_lt_of_le hj
  by_contra! hi
  have le : l ≤ i := le_of_not_gt fun h =>
    (not_lt_of_ge (pow_le_pow_of_le_one (zero_le _) rho_lt.le h.le)) (d.trans_lt hU)
  have nz : 0 < Nat.find ex := Nat.pos_of_ne_zero (fun eq => by rw [eq,mul_zero] at hi;omega)
  apply Nat.find_min ex (Nat.sub_lt nz (by decide : 0 < 1))
  rw [cost,Nat.sub_add_cancel nz]
  have p := pow_le_pow_of_le_one (zero_le _) rho_lt.le hi.le
  exact (ENNReal.rpow_le_rpow (p.trans d) s.coe_nonneg).trans
    ((le_iSup (fun _ : U.Nonempty => EMetric.diam U ^ (s:ℝ)) ⟨u,hu⟩).trans le_self_add)

theorem measure (h : Budget E l k) (hk : 0 < k) (hs : Root k k s) :
    (rho^l)^(s:ℝ) / 2 ≤ μH[(s:ℝ)] E := by
  obtain ⟨z,hz,hz'⟩ := exists_between (show 0 < rho^l from pos_iff_ne_zero.mpr (pow_ne_zero _ rho_pos.ne'))
  rw [hausdorffMeasure_apply]
  refine le_iSup_of_le z (le_iSup_of_le hz ?_)
  refine le_iInf fun U => le_iInf fun cover => le_iInf fun diam => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hp _
  obtain ⟨δ,pδ,Sδ⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hp).ne' ℕ
  choose r HC HW using fun i => to_depth hk hs (U i) ((diam i).trans_lt hz') (δ i) (ENNReal.coe_pos.mpr (pδ i))
  obtain ⟨N,D,hD,hd⟩ := h (fun i u => Ternary.mk u ∈ U i) r
    (fun u hu => mem_iUnion.mp (cover hu)) (fun i u v hu hv => HC i _ hu _ hv)
  refine (finite_bound hs l hD hd).trans ((ENNReal.tsum_le_tsum HW).trans ?_)
  rw [ENNReal.tsum_add]
  exact add_le_add le_rfl Sδ.le

private theorem root_of_log {d : ℝ} (hd : 0 < d) (eq : (k : ℝ)*d = Real.logb 3 2) :
    Root k k ⟨d,hd.le⟩ := by
  refine ⟨NNReal.coe_pos.mp hd,?_⟩
  have e : ((1/3:ℝ)^k)^d = 1/2 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3) k d, eq,
      one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3) _, Real.rpow_logb
      (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≠ 1) (by norm_num : (0:ℝ) < 2),one_div]
  change ((1/3:ℝ)^k)^d + ((1/3:ℝ)^k)^d = 1
  rw [e]
  norm_num

private theorem measure_aux (h : Budget E l k) (hk : 0 < k)
    {d : ℝ} (hd : 0 < d) (eq : (k : ℝ)*d = Real.logb 3 2) :
    (rho^l)^d / 2 ≤ μH[d] E :=
  by simpa only [NNReal.coe_mk] using (h.measure hk (root_of_log hd eq))

/-- Direct version of the bound following the integer criterion.
The Hausdorff exponent is log base three of two, divided by k. -/
theorem measure_log (h : Budget E l k) (hk : 0 < k) :
    (rho^l)^(Real.logb 3 2 / (k:ℝ)) / 2 ≤ μH[Real.logb 3 2 / (k:ℝ)] E := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have ht := Real.logb_pos (by norm_num : (1:ℝ) < 3) (by norm_num : (1:ℝ) < 2)
  have he : (k:ℝ) * (Real.logb 3 2 / (k:ℝ)) = Real.logb 3 2 := mul_div_cancel₀ (Real.logb 3 2) hp.ne'
  exact h.measure_aux hk (div_pos ht hp) he

end Budget
end Cantor.Walk
