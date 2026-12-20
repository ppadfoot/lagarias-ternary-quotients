import Content
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From the integer estimates to real bounds, liminf and limsup.
All asymptotic statements in this file concern the actual counting
function on the real line, or its restriction to integers. -/

open Filter Topology
noncomputable section
namespace Cantor.Limits

def C (X : ℝ) : ℝ := count Good ⌊X⌋₊
def H (X : ℝ) : ℝ := count Walk.PositiveContent ⌊X⌋₊
def ratio (X : ℝ) := C X / X
def ratioNat (n : ℕ) := (count Good n : ℝ) / n
def portion (X : ℝ) := C X / H X
def surplus (X : ℝ) := (H X - C X) / X
def edge (k : ℕ) : ℕ := 2 * 3^k

@[simp] theorem ratio_cast (n : ℕ) : ratio n = ratioNat n := by
  simp [ratio, ratioNat, C]

theorem count_le_index (P : ℕ → Prop) (n : ℕ) : count P n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ]
    have h : hit P (n+1) ≤ 1 := by unfold hit; split <;> omega
    omega

theorem floor_pos {X : ℝ} (h : 1 ≤ X) : 0 < ⌊X⌋₊ :=
  Nat.le_floor (by simpa using h)

theorem C_le_H (X : ℝ) : C X ≤ H X := by
  unfold C H
  exact_mod_cast count_le (P := Good) (R := Walk.PositiveContent)
    (fun _ => Walk.good_has_content) ⌊X⌋₊

theorem H_le {X : ℝ} (hx : 0 ≤ X) : H X ≤ X :=
  (Nat.cast_le.mpr (count_le_index _ _)).trans (Nat.floor_le hx)

theorem real_lower {X : ℝ} (h : 1 ≤ X) : X / 8 ≤ C X := by
  have t := problem_1_10.1 _ (floor_pos h)
  have hc : (⌊X⌋₊ : ℝ) + 1 ≤ 8 * C X := by unfold C; exact_mod_cast t
  linarith [Nat.lt_floor_add_one X]

/-- A pointwise upper bound with an explicit constant on the logarithm squared. -/
theorem real_upper {X : ℝ} (h : 1 ≤ X) :
    C X ≤ 5 * X / 12 + (Real.log (2 * X))^2 / (Real.log 2)^2 := by
  obtain ⟨k, l, u⟩ := choose_scale _ (floor_pos h)
  have hx := Nat.floor_le (show 0 ≤ X by linarith)
  have step : (2 : ℝ)^(k+1) ≤ 2 * X := by
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hx) (by norm_num)
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k).trans l
  have logstep := Real.log_le_log (by positivity) step
  rw [Real.log_pow] at logstep
  push_cast at logstep
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have lsq : ((k:ℝ)+1)^2 ≤ (Real.log (2*X))^2 / (Real.log 2)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (Real.log 2)^2)).mpr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) logstep _
  have bound : 12 * C X ≤ 5 * (⌊X⌋₊ : ℝ) + 3 * ((k:ℝ)+1)^2 + 4 := by
    unfold C
    exact_mod_cast (linear l u).2
  have unit : (1:ℝ) ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by simp)
  linarith

theorem ratio_nonneg : ∀ᶠ X in atTop, 0 ≤ ratio X := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  unfold ratio C
  positivity

theorem ratio_one : ∀ᶠ X in atTop, ratio X ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (div_le_one hx).mpr ((C_le_H x).trans (H_le hx.le))

theorem ratioNat_le {X : ℝ} (hx : 1 ≤ X) : ratio X ≤ ratioNat ⌊X⌋₊ := by
  unfold ratio C ratioNat
  have hp : (0 : ℝ) < ⌊X⌋₊ := by exact_mod_cast floor_pos hx
  exact div_le_div_of_nonneg_left (by positivity) hp (Nat.floor_le (by linarith))

theorem upper_tail_nat {b : ℝ} (h : 5/12 < b) :
    ∀ᶠ n in atTop, ratioNat n < b := by
  obtain ⟨m, hm, ha⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1/12)).eventually
      (gt_mem_nhds (sub_pos.mpr h)))).exists
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 5/12 + (1/12) / (m:ℝ) < b := by linarith
  filter_upwards [eventually_ge_atTop (3^(max m 7) : ℕ)] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (pow3_pos _).trans_le hn
  have bound : 12 * (m:ℝ) * count Good n ≤ (5 * (m:ℝ) + 1) * n := by
    exact_mod_cast problem_1_10.2.1 m n hn
  apply lt_of_le_of_lt _ ht
  unfold ratioNat
  rw [show (5:ℝ)/12 + 1/12 / m = (5 * m + 1) / (12 * m) by field_simp; ring]
  apply (div_le_div_iff₀ np (by positivity)).mpr
  linarith

theorem upper_tail {b : ℝ} (h : 5/12 < b) :
    ∀ᶠ X in atTop, ratio X < b := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually (upper_tail_nat h)] with x hx xt
  exact lt_of_le_of_lt (ratioNat_le hx) xt

/-- A tail gap gives a limsup-liminf gap directly by the definitions. -/
theorem of_tail_gap {α : Type*} {F : Filter α} {f : α → ℝ} {d : ℝ}
    (upper : F.IsBoundedUnder (· ≤ ·) f) (lower : F.IsBoundedUnder (· ≥ ·) f)
    (gap : ∀ a b : ℝ, (∀ᶠ x in F, f x ≤ a) → (∀ᶠ x in F, b ≤ f x) → d ≤ a-b) :
    d ≤ limsup f F - liminf f F := by
  rw [le_sub_iff_add_le]
  apply le_limsup_of_le upper
  intro a ha
  rw [add_comm, ← le_sub_iff_add_le]
  apply liminf_le_of_le lower
  intro b hb
  linarith [gap a b ha hb]

theorem real_separated (N : ℕ) :
    ∃ a b : ℕ, N < a ∧ N < b ∧ 1/12 ≤ ratioNat a - ratioNat b := by
  obtain ⟨a,b,ha,hb,h⟩ := separated N
  refine ⟨a,b,ha,hb,?_⟩
  have ap : (0:ℝ) < a := by exact_mod_cast Nat.zero_lt_of_lt ha
  have bp : (0:ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt hb
  have hc : (a:ℝ)*b + 12*(a* (count Good b : ℝ)) ≤ 12*(b*(count Good a : ℝ)) := by
    exact_mod_cast h
  unfold ratioNat
  rw [div_sub_div _ _ ap.ne' bp.ne']
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  linarith

theorem oscillation_nat : 1/12 ≤ limsup ratioNat atTop - liminf ratioNat atTop := by
  have hi : ∀ᶠ n in atTop, ratioNat n ≤ 1 := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ratio_one
  have lo : ∀ᶠ n in atTop, 0 ≤ ratioNat n := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ratio_nonneg
  apply of_tail_gap ⟨1,hi⟩ ⟨0,lo⟩
  intro a b ha hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.and hb)
  obtain ⟨x,y,hx,hy,e⟩ := real_separated N
  linarith [(hN x hx.le).1,(hN y hy.le).2]

theorem oscillation_real : 1/12 ≤ limsup ratio atTop - liminf ratio atTop := by
  apply of_tail_gap ⟨1,ratio_one⟩ ⟨0,ratio_nonneg⟩
  intro a b ha hb
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (ha.and hb))
  obtain ⟨x,y,hx,hy,e⟩ := real_separated N
  have u := (hN x hx.le).1
  have v := (hN y hy.le).2
  rw [ratio_cast] at u v
  linarith

theorem real_densities :
    1/8 ≤ liminf ratio atTop ∧ limsup ratio atTop ≤ 5/12 ∧
    1/12 ≤ limsup ratio atTop - liminf ratio atTop := by
  have hi : atTop.IsBoundedUnder (· ≤ ·) ratio := ⟨1,ratio_one⟩
  have lo : atTop.IsBoundedUnder (· ≥ ·) ratio := ⟨0,ratio_nonneg⟩
  refine ⟨le_liminf_of_le hi.isCoboundedUnder_ge ?_,
    (limsup_le_iff lo.isCoboundedUnder_le hi).mpr (fun _ => upper_tail),oscillation_real⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  apply (le_div_iff₀ (by linarith : 0 < x)).mpr
  linarith [real_lower hx]

theorem theorem_1_1 :
    (∀ X : ℝ, 1 ≤ X → X/8 ≤ C X ∧
      C X ≤ 5 * X / 12 + (Real.log (2 * X))^2 / (Real.log 2)^2) ∧
    1/12 ≤ limsup ratio atTop - liminf ratio atTop :=
  ⟨fun _ h => ⟨real_lower h, real_upper h⟩, oscillation_real⟩

end Cantor.Limits
