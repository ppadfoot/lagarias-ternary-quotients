import Limits

/-! Conditional comparisons use precisely the qualitative density for H. -/

open Filter Topology
noncomputable section
namespace Cantor.Limits

/-- Extending a counting function from integers to the real line preserves its density. -/
theorem floor_density {A : ℕ → ℕ} {d : ℝ}
    (h : Tendsto (fun n : ℕ => (A n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun X : ℝ => (A ⌊X⌋₊ : ℝ) / X) atTop (𝓝 d) := by
  have t := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  have hp : (0:ℝ) < ⌊X⌋₊ := by exact_mod_cast floor_pos hx
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

def Density : Prop :=
  Tendsto (fun n : ℕ => (count Walk.PositiveContent n : ℝ) / n) atTop (𝓝 (1/2))

theorem density_real (h : Density) : Tendsto (fun X : ℝ => H X / X) atTop (𝓝 (1/2)) :=
  floor_density (A := count Walk.PositiveContent) h

theorem edge_large : Tendsto (fun k : ℕ => (edge k : ℝ)) atTop atTop := by
  simp only [edge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem edge_bound {k : ℕ} (hk : 0 < k) :
    ratio (edge k) ≤ 5/16 + (k:ℝ)^2 / 3^k := by
  have h := candidate_base k
  rw [count_candidate] at h
  have h' : (8:ℝ)*(count Good (edge k) : ℝ) ≤
      5*3^k + 1 + 2*((k:ℝ)+1)^2 := by
    unfold edge
    exact_mod_cast (show 8 * count Good (2*3^k) ≤ 5*3^k + 1 + 2*(k+1)^2 by omega)
  rw [ratio_cast, ratioNat]
  have he : (edge k : ℝ) = 2*3^k := by simp [edge]
  rw [he, div_le_iff₀ (by positivity), add_mul]
  have km : (1:ℝ) ≤ k := by exact_mod_cast hk
  have cancel : (k:ℝ)^2 / 3^k * (2 * 3^k) = 2 * k^2 := by
    rw [mul_comm (2:ℝ), ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]
  rw [cancel]
  nlinarith

theorem edge_tail {b : ℝ} (hb : 5/16 < b) :
    ∀ᶠ k in atTop, ratio (edge k) < b := by
  have l := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 3 by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ), l.eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with k hk h
  linarith [edge_bound hk]

private theorem comparison_lower {α : Type*} {F : Filter α} [F.NeBot]
    {z : α → ℝ} {a : ℝ} (hz : Tendsto z F atTop)
    (bound : ∀ b : ℝ, a < b → ∀ᶠ x in F, ratio (z x) < b)
    (h : Density) : 1/2-a ≤ liminf (fun x => surplus (z x)) F := by
  have up : F.IsBoundedUnder (· ≤ ·) (fun x => surplus (z x)) := by
    refine ⟨1, ?_⟩
    change ∀ᶠ x in F, surplus (z x) ≤ 1
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ))] with x hx
    apply (div_le_one hx).mpr
    have hc : 0 ≤ C (z x) := by unfold C; positivity
    linarith [H_le hx.le]
  have lo : F.IsBoundedUnder (· ≥ ·) (fun x => surplus (z x)) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ x in F, 0 ≤ surplus (z x)
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ))] with x hx
    exact div_nonneg (sub_nonneg.mpr (C_le_H _)) hx.le
  apply (le_liminf_iff up.isCoboundedUnder_ge lo).mpr
  intro b hb
  let δ := (1/2-a-b)/2
  have hp : 0 < δ := by dsimp [δ]; linarith
  filter_upwards [bound (a+δ) (by linarith),
    ((density_real h).comp hz).eventually (lt_mem_nhds (show (1:ℝ)/2-δ < 1/2 by linarith))]
    with x h₁ h₂
  unfold surplus
  rw [sub_div]
  unfold ratio at h₁
  simp only [Function.comp_apply] at h₂
  dsimp [δ] at h₁ h₂
  linarith

theorem lower_surplus (h : Density) : 1/12 ≤ liminf surplus atTop := by
  rw [show (1:ℝ)/12 = 1/2-5/12 by norm_num]
  exact comparison_lower tendsto_id (fun _ => upper_tail) h

theorem lower_surplus_edge (h : Density) :
    3/16 ≤ liminf (fun k => surplus (edge k)) atTop := by
  rw [show (3:ℝ)/16 = 1/2-5/16 by norm_num]
  exact comparison_lower edge_large (fun _ => edge_tail) h

theorem portion_bounds (x : ℝ) : 0 ≤ portion x ∧ portion x ≤ 1 := by
  have hp := C_le_H x
  have hc : 0 ≤ C x := by unfold C; positivity
  have hh : 0 ≤ H x := by unfold H; positivity
  refine ⟨div_nonneg hc hh,?_⟩
  rcases hh.eq_or_lt with he|hl
  · simp [portion, ← he]
  exact (div_le_one hl).mpr hp

theorem portion_close (h : Density) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, |ratio x - portion x / 2| < ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Metric.tendsto_nhds.mp (density_real h)) ε he] with x hx hs
  have hp : 0 < H x := by linarith [real_lower hx, C_le_H x]
  have eq : ratio x - portion x / 2 = portion x * (H x / x - 1/2) := by
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, portion, div_mul_cancel₀ _ hp.ne',
      mul_one, ratio]
  rw [eq, abs_mul, abs_of_nonneg (portion_bounds x).1]
  rw [Real.dist_eq] at hs
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (portion_bounds x).2) hs

theorem portion_oscillation (h : Density) :
    1/6 ≤ limsup portion atTop - liminf portion atTop := by
  have hi : ∀ᶠ x in atTop, portion x ≤ 1 := Eventually.of_forall (fun x => (portion_bounds x).2)
  have lo : ∀ᶠ x in atTop, 0 ≤ portion x := Eventually.of_forall (fun x => (portion_bounds x).1)
  apply of_tail_gap ⟨1,hi⟩ ⟨0,lo⟩
  intro a b ha hb
  apply le_of_not_gt
  intro hbad
  let ε := (1/6-(a-b))/4
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((ha.and hb).and (portion_close h he)))
  obtain ⟨x,y,hx,hy,e⟩ := real_separated N
  obtain ⟨⟨u,_⟩,h₁⟩ := hN x hx.le
  obtain ⟨⟨_,v⟩,h₂⟩ := hN y hy.le
  rw [ratio_cast, abs_lt] at h₁ h₂
  dsimp [ε] at h₁ h₂
  linarith [h₁.2,h₂.1]

theorem comparisons (h : Density) :
    1/12 ≤ liminf surplus atTop ∧
    3/16 ≤ liminf (fun k => surplus (edge k)) atTop ∧
    1/6 ≤ limsup portion atTop - liminf portion atTop :=
  ⟨lower_surplus h, lower_surplus_edge h, portion_oscillation h⟩

end Cantor.Limits
