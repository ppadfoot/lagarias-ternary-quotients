import LimitsEnvelope
import LimitsShifts

/-! Natural and real indexing, with exact real three-point identity. -/
open Filter Topology
noncomputable section
namespace Cantor.Limits

/-- The gap gives a numerical identity at the three points in Section 3.1. -/
theorem real_three (k : ℕ) :
    let Q := (3:ℝ)^k
    ratio (3*Q/2) - (ratio Q + 2 * ratio (2*Q))/3 = (Q+2*k-1)/(12*Q) := by
  let Q : ℝ := 3^k
  have hp : 0 < Q := by unfold Q; positivity
  have left : C Q = count Good (3^k) := by
    have e : Q = ((3^k : ℕ) : ℝ) := by simp [Q]
    rw [C,e,Nat.floor_natCast]
  have right : C (2*Q) = count Good (2*3^k) := by
    have e : 2*Q = ((2*3^k : ℕ) : ℝ) := by simp [Q]
    rw [C,e,Nat.floor_natCast]
  have middle : C (3*Q/2) = count Good (2*3^k) := by
    have e : 3*Q = ((3^(k+1) : ℕ) : ℝ) := by simp [Q,pow_succ']
    rw [C,e,Nat.floor_div_ofNat,Nat.floor_natCast,count_gap]
    rfl
  change ratio (3*Q/2) - (ratio Q + 2 * ratio (2*Q))/3 = (Q+2*k-1)/(12*Q)
  have he : 4*(count Good (2*3^k) : ℝ) + 1 = 4*(count Good (3^k) : ℝ) + Q + 2*k := by
    unfold Q
    exact_mod_cast three_points k
  unfold ratio
  rw [left,right,middle]
  field_simp
  linarith [congrArg (fun z : ℝ => z * Q^3) he]

theorem nat_densities :
    1/8 ≤ liminf ratioNat atTop ∧ limsup ratioNat atTop ≤ 5/12 ∧
    1/12 ≤ limsup ratioNat atTop - liminf ratioNat atTop := by
  have hi : atTop.IsBoundedUnder (· ≤ ·) ratioNat := by
    have e : ∀ᶠ n in atTop, ratioNat n ≤ 1 := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ratio_one
    exact ⟨1,e⟩
  have lo : atTop.IsBoundedUnder (· ≥ ·) ratioNat := by
    have e : ∀ᶠ n in atTop, 0 ≤ ratioNat n := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ratio_nonneg
    exact ⟨0,e⟩
  refine ⟨le_liminf_of_le hi.isCoboundedUnder_ge ?_,
    (limsup_le_iff lo.isCoboundedUnder_le hi).mpr (fun _ => upper_tail_nat),oscillation_nat⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← ratio_cast]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (by linarith : 0 < (n:ℝ))).mpr
  linarith [real_lower hp]

theorem no_natural_density (d : ℝ) : ¬ Tendsto ratioNat atTop (𝓝 d) := by
  intro h
  have a := oscillation_nat
  rw [h.limsup_eq,h.liminf_eq] at a
  norm_num at a

theorem no_real_density (d : ℝ) : ¬ Tendsto ratio atTop (𝓝 d) := by
  intro h
  have a := oscillation_real
  rw [h.limsup_eq,h.liminf_eq] at a
  norm_num at a

/-- The scaled profile in Section 3.2, including both endpoints. -/
theorem scaled_profile {k : ℕ} {X : ℝ} (l : 2*3^k ≤ X) (u : X ≤ 6*3^k) :
    let t := X / 3^k
    |ratio X + loss X - (if t ≤ 9/2 then 1/2 - 3/(8*t) else 15/(8*t))|
      ≤ 2*((k:ℝ)+1)^2 / X := by
  have xp : 0 < X := lt_of_lt_of_le (by positivity) l
  have qp : (0:ℝ) < 3^k := by positivity
  let t := X / 3^k
  have e : (if t ≤ 9/2 then 1/2 - 3/(8*t) else 15/(8*t)) = profile k X / X := by
    unfold t profile
    simp only [div_le_iff₀ qp]
    split
    · next h =>
      rw [min_eq_left (by linarith)]
      field_simp
      ring
    · next h =>
      rw [min_eq_right (by linarith)]
      field_simp
      ring
  dsimp only
  rw [e, ratio,loss, ← add_div, ← sub_div,abs_div,abs_of_pos xp]
  exact div_le_div_of_nonneg_right (envelope l u).1 xp.le

end Cantor.Limits
