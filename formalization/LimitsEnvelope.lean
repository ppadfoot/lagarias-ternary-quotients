import LimitsComparison

/-! A two-sided quantitative law for the possible loss of the two extremal
densities. It uses only the exact candidate count and monotonicity of the
sporadic count. It makes no assumption on that unknown counting function. -/

open Filter Topology
noncomputable section
namespace Cantor.Limits

def S (X : ℝ) : ℝ := count Sporadic ⌊X⌋₊
def loss (X : ℝ) : ℝ := S X / X
def profile (k : ℕ) (X : ℝ) : ℝ :=
  (4 * min X (9 * 3^k / 2) - 3 * 3^k) / 8

theorem S_mono : Monotone S := fun _ _ h => Nat.cast_le.mpr (count_ge (Nat.floor_mono h))

theorem S_nonneg (x : ℝ) : 0 ≤ S x := by unfold S; positivity

theorem envelope {k : ℕ} {X : ℝ} (l : 2*3^k ≤ X) (u : X ≤ 6*3^k) :
    |C X + S X - profile k X| ≤ 2*((k:ℝ)+1)^2 ∧
    (1 ≤ k → profile k X ≤ C X + S X) := by
  let m := min ⌊X⌋₊ (half (k+2))
  let Z : ℝ := min X (9*3^k/2)
  have xp : 0 < X := lt_of_lt_of_le (by positivity) l
  have zl : 0 ≤ Z := by unfold Z; positivity
  have ml : 2*3^k ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast l)
  have mu : ⌊X⌋₊ ≤ 6*3^k := by
    exact_mod_cast (Nat.floor_le xp.le).trans u
  have exact_form : 8*(C X + S X) + 3*3^k =
      4*((m:ℝ)+ones m) + 1 + 2*((k:ℝ)+1)^2 := by
    unfold C S
    exact_mod_cast count_envelope ml mu
  have hm : m = ⌊Z⌋₊ := by
    have eq : half (k+2) = ⌊(9:ℝ)*3^k / 2⌋₊ := by
      rw [show (9:ℝ)*3^k = ((3^(k+2) : ℕ) : ℝ) by push_cast; ring]
      exact (Nat.floor_div_eq_div _ 2).symm
    unfold m Z
    rw [eq]
    exact Nat.floor_mono.map_min.symm
  have mlo : (m:ℝ) ≤ Z := by rw [hm]; exact Nat.floor_le zl
  have mhi : Z < (m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have small : m < 3^(k+2) := by
    have := half_exact (k+2)
    unfold m
    omega
  have bits : (ones m:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast ones_bound small
  have e : profile k X = (4*Z - 3*3^k)/8 := rfl
  rw [e]
  have z : (0:ℝ) ≤ ones m := by positivity
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · intro hk
    have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

theorem profile_bounds {k : ℕ} {X : ℝ} (l : 2*3^k ≤ X) (u : X ≤ 6*3^k) :
    5/16 * X ≤ profile k X ∧ profile k X ≤ 5/12 * X := by
  unfold profile
  rcases le_total X (9*3^k/2) with h|h
  · rw [min_eq_left h]; constructor <;> linarith
  · rw [min_eq_right h]; constructor <;> linarith

theorem choose_real_scale {x : ℝ} {K : ℕ} (h : 3^K ≤ x) :
    ∃ k : ℕ, K ≤ k ∧ (3:ℝ)^k ≤ x ∧ x < 3*3^k := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h
  have l : 3^K ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h)
  obtain ⟨k,a,b⟩ := choose_scale _ ((pow3_pos _).trans_le l)
  have u : (⌊x⌋₊ : ℝ)+1 ≤ 3*3^k := by exact_mod_cast b
  refine ⟨k, ?_, (le_trans (by exact_mod_cast a) (Nat.floor_le xp.le)), ?_⟩
  · apply Nat.le_of_not_gt
    intro hk
    have c := Nat.pow_le_pow_right (by decide : 0 < 3) hk
    rw [pow_succ'] at c
    omega
  · exact (Nat.lt_floor_add_one x).trans_le u

private theorem scale_error {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, ∀ X : ℝ, 2*3^k ≤ X →
      2*((k:ℝ)+1)^2 < ε*X := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 3 by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℕ)).and (h.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))))
  refine ⟨K,(hK _ le_rfl).1,?_⟩
  intro k hk X hX
  obtain ⟨km,hs⟩ := hK k hk
  have ht := (div_lt_iff₀ (show (0:ℝ) < 3^k by positivity)).mp hs
  have hkm : (1:ℝ) ≤ k := by exact_mod_cast km
  have hc : ((k:ℝ)+1)^2 ≤ (2*(k:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith [mul_le_mul_of_nonneg_left hX he.le]

theorem envelope_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, 5/16 ≤ ratio X + loss X ∧ ratio X + loss X < 5/12 + ε := by
  obtain ⟨K,hK,h⟩ := scale_error he
  filter_upwards [eventually_ge_atTop ((2:ℝ)*3^K)] with X hx
  obtain ⟨k,hk,h₁,h₂⟩ := choose_real_scale (x := X/2) (K := K) (by linarith)
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have l : (2:ℝ)*3^k ≤ X := by linarith
  have u : X ≤ (6:ℝ)*3^k := by linarith
  obtain ⟨pl,pu⟩ := profile_bounds l u
  obtain ⟨a,b⟩ := envelope l u
  rw [ratio,loss,← add_div,le_div_iff₀ xp,div_lt_iff₀ xp]
  constructor
  · exact pl.trans (b (hK.trans hk))
  · linarith [(abs_le.mp a).2,h k hk X l]

/-- From any large X one can move forward by a factor at most three to
a minimum of the principal term. -/
theorem next_low {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∃ Y : ℝ, X ≤ Y ∧ Y ≤ 3*X ∧ ratio Y + loss Y < 5/16 + ε := by
  obtain ⟨K,_,h⟩ := scale_error he
  filter_upwards [eventually_ge_atTop ((2:ℝ)*3^K)] with X hx
  obtain ⟨k,hk,h₁,h₂⟩ := choose_real_scale (x:=X/2) (K:=K) (by linarith)
  let Y : ℝ := 2*3^(k+1)
  have yp : 0 < Y := by unfold Y; positivity
  have ym : Y = 6*3^k := by unfold Y; ring
  refine ⟨Y,by linarith, by linarith,?_⟩
  have e := (envelope (k:=k+1) (X:=Y) le_rfl (by unfold Y; linarith [show (0:ℝ) < 3^(k+1) by positivity])).1
  have eq : profile (k+1) Y = 5/16*Y := by
    unfold profile Y
    rw [min_eq_left (by linarith [show (0:ℝ) < 3^(k+1) by positivity])]
    ring
  rw [ratio,loss,← add_div,div_lt_iff₀ yp]
  linarith [(abs_le.mp e).2,h (k+1) (by omega) Y le_rfl]

/-- Moving backward by at most the same factor reaches a maximum. -/
theorem prev_high :
    ∀ᶠ X in atTop, ∃ Y : ℝ, Y ≤ X ∧ X ≤ 3*Y ∧ 5/12 ≤ ratio Y + loss Y := by
  filter_upwards [eventually_ge_atTop (14:ℝ)] with X hx
  obtain ⟨k,hk,h₁,h₂⟩ := choose_real_scale (x:=2*X/9) (K:=1) (by norm_num; linarith)
  let Y : ℝ := 9*3^k/2
  have yp : 0 < Y := by unfold Y; positivity
  have ym : Y = 9*3^k/2 := rfl
  refine ⟨Y,by linarith, by linarith,?_⟩
  have e := (envelope (k:=k) (X:=Y) (by linarith) (by linarith)).2 hk
  have eq : profile k Y = 5/12*Y := by unfold profile Y; rw [min_self]; ring
  rw [ratio,loss,← add_div,le_div_iff₀ yp]
  linarith



private theorem loss_bounds : ∀ᶠ X in atTop, 0 ≤ loss X ∧ loss X ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  refine ⟨div_nonneg (S_nonneg x) hx.le,(div_le_one hx).mpr ?_⟩
  exact (Nat.cast_le.mpr (count_le_index _ _)).trans (Nat.floor_le hx.le)

private theorem loss_cross {x y : ℝ} (xp : 0 < x) (h : x ≤ y) (hy : y ≤ 3*x) :
    loss x ≤ 3 * loss y := by
  have yp := xp.trans_le h
  rw [loss,loss,← mul_div_assoc,div_le_div_iff₀ xp yp]
  have hi := mul_le_mul_of_nonneg_left hy (S_nonneg x)
  have he := mul_le_mul_of_nonneg_right (S_mono h) xp.le
  linarith

private theorem rLo : atTop.IsBoundedUnder (· ≥ ·) ratio := ⟨0,ratio_nonneg⟩
private theorem rHi : atTop.IsBoundedUnder (· ≤ ·) ratio := ⟨1,ratio_one⟩
private theorem sLo : atTop.IsBoundedUnder (· ≥ ·) loss :=
  ⟨0,show ∀ᶠ x in atTop, 0 ≤ loss x from loss_bounds.mono fun _ h => h.1⟩
private theorem sHi : atTop.IsBoundedUnder (· ≤ ·) loss :=
  ⟨1,show ∀ᶠ x in atTop, loss x ≤ 1 from loss_bounds.mono fun _ h => h.2⟩

theorem lower_loss :
    limsup loss atTop / 3 ≤ 5/16 - liminf ratio atTop ∧
    5/16 - liminf ratio atTop ≤ limsup loss atTop := by
  constructor
  · rw [le_sub_comm]
    apply liminf_le_of_le rLo
    intro b hb
    suffices h : limsup loss atTop ≤ 3*(5/16 - b) by linarith
    apply (limsup_le_iff sLo.isCoboundedUnder_le sHi).mpr
    intro a ha
    let ε := (a-3*(5/16-b))/3
    have ep : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨B,hB⟩ := eventually_atTop.1 hb
    filter_upwards [next_low ep, eventually_ge_atTop B, eventually_gt_atTop (0:ℝ)] with x h hx xp
    obtain ⟨y,hxy,hy,hs⟩ := h
    dsimp [ε] at hs
    linarith [loss_cross xp hxy hy, hB y (hx.trans hxy)]
  · rw [sub_le_comm]
    apply (le_liminf_iff rHi.isCoboundedUnder_ge rLo).mpr
    intro b hb
    filter_upwards [envelope_tail (by norm_num : (0:ℝ)<1),
      eventually_lt_of_limsup_lt (show limsup loss atTop < 5/16-b by linarith) sHi] with x hx hs
    linarith [hx.1]

theorem upper_loss :
    liminf loss atTop ≤ 5/12 - limsup ratio atTop ∧
    5/12 - limsup ratio atTop ≤ 3 * liminf loss atTop := by
  constructor
  · rw [le_sub_comm]
    apply (limsup_le_iff rLo.isCoboundedUnder_le rHi).mpr
    intro a ha
    let ε := (a-5/12+liminf loss atTop)/2
    have ep : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [envelope_tail ep,
      eventually_lt_of_lt_liminf (show liminf loss atTop - ε < liminf loss atTop by linarith) sLo]
      with x hx hs
    have h := hx.2
    dsimp [ε] at h hs
    linarith
  · rw [sub_le_comm]
    apply le_limsup_of_le rHi
    intro a ha
    suffices h : (5/12-a)/3 ≤ liminf loss atTop by linarith
    apply le_liminf_of_le sHi.isCoboundedUnder_ge
    obtain ⟨B,hB⟩ := eventually_atTop.1 ha
    filter_upwards [prev_high, eventually_ge_atTop (3*B), eventually_gt_atTop (0:ℝ)] with x h hx xp
    obtain ⟨y,hyx,hy,hs⟩ := h
    linarith [loss_cross (by linarith : 0 < y) hyx hy, hB y (by linarith)]

theorem outer_edge_iff :
    limsup ratio atTop = 5/12 ↔ liminf loss atTop = 0 := by
  have hn := le_liminf_of_le sHi.isCoboundedUnder_ge
    (show ∀ᶠ x in atTop, 0 ≤ loss x from loss_bounds.mono fun _ h => h.1)
  obtain ⟨a,b⟩ := upper_loss
  constructor <;> intro h <;> linarith

theorem inner_edge_iff :
    liminf ratio atTop = 5/16 ↔ Tendsto loss atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := lower_loss
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro ε he
      exact loss_bounds.mono fun _ hx => he.trans_le hx.1
    · intro ε he
      exact eventually_lt_of_limsup_lt (show limsup loss atTop < ε by linarith) sHi
  · intro h
    have e := h.limsup_eq
    linarith

theorem sparse_iff :
    (liminf ratio atTop = 5/16 ∧ limsup ratio atTop = 5/12) ↔
      Tendsto (fun n : ℕ => (count Sporadic n : ℝ) / n) atTop (𝓝 0) := by
  constructor
  · intro h
    have t := (inner_edge_iff.mp h.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def,loss,S] using t
  · intro h
    have t : Tendsto loss atTop (𝓝 0) := floor_density (A:=count Sporadic) h
    exact ⟨inner_edge_iff.mpr t,outer_edge_iff.mpr t.liminf_eq⟩

end Cantor.Limits
