import LimitsComparison

/-! Scale by three before taking limits. The exact counting recurrence
contracts its argument by a factor three, so a vanishing loss on the
units suffices. No exchange of an infinite sum and a limit is needed. -/
namespace Cantor
open Filter Topology Walk
noncomputable section

/-- An eligible unit admitting no positive-dimensional intersection. -/
def unitLoss (m : ℕ) : Prop := m%3 = 1 ∧ ¬ PositiveContent m

private theorem scale_three {m : ℕ} (hm : 0 < m) :
    PositiveContent (3*m) ↔ PositiveContent m := by
  have bridge {n : ℕ} (hn : 0 < n) :
      PositiveContent n ↔ BinaryCode n :=
    (metric_location hn).2.2.trans (dichotomy hn).2.symm
  rw [bridge (by omega),bridge hm]
  simpa only [pow_one] using code_shift (M:=m) 1

/-- Of the three residue classes, one contributes exactly the scaled count,
one contributes its full size less the unit loss, and one contributes zero. -/
theorem density_recurrence (n : ℕ) :
    count PositiveContent n + count unitLoss n =
      count PositiveContent (n/3) + (n+2)/3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ, count_succ unitLoss]
    by_cases h : (n+1)%3 = 1
    · have u : hit PositiveContent (n+1) + hit unitLoss (n+1) = 1 := by
        by_cases c : PositiveContent (n+1) <;> simp [hit,unitLoss,h,c]
      rw [show (n+1)/3 = n/3 by omega]
      omega
    · have u : hit unitLoss (n+1) = 0 := by simp [hit,unitLoss,h]
      by_cases hz : (n+1)%3 = 0
      · have d : hit PositiveContent (n+1) = hit PositiveContent (n/3+1) := by
          exact hit_congr (by
            have e : (n+1) = 3*(n/3+1) := by omega
            rw [e]
            exact scale_three (by omega))
        rw [show (n+1)/3 = n/3+1 by omega, count_succ]
        omega
      · have d : ¬ PositiveContent (n+1) := by
          intro c
          have code := (dichotomy (M:=n+1) (by omega)).2.mpr (uncountable_of_content c)
          exact h ((low_unit hz).mp (low_of_code (by omega) code))
        rw [show (n+1)/3 = n/3 by omega,hit,if_neg d]
        omega

private def deviation (n : ℕ) := |(count PositiveContent n : ℝ) - (n:ℝ)/2|

private theorem deviation_step (n : ℕ) :
    deviation n ≤ deviation (n/3) + (count unitLoss n : ℝ) + 1 := by
  let k := n/3
  let r := (n+2)/3
  have e : (count PositiveContent n : ℝ) + count unitLoss n =
      count PositiveContent k + (r:ℝ) := by exact_mod_cast density_recurrence n
  have hi : 2*(r:ℝ) + k ≤ (n:ℝ) + 2 := by
    exact_mod_cast (show 2*r+k ≤ n+2 by unfold r k; omega)
  have lo : (n:ℝ) ≤ 2*(r:ℝ) + k + 2 := by
    exact_mod_cast (show n ≤ 2*r+k+2 by unfold r k; omega)
  have hb : 0 ≤ (count unitLoss n : ℝ) := by positivity
  have hl := neg_le_abs ((count PositiveContent k : ℝ) - (k:ℝ)/2)
  have hu := le_abs_self ((count PositiveContent k : ℝ) - (k:ℝ)/2)
  change |(count PositiveContent n : ℝ) - (n:ℝ)/2| ≤ deviation k + _ + _
  unfold deviation
  rw [abs_le]
  constructor <;> linarith

theorem density_of_unit_loss
    (h : Tendsto (fun n : ℕ =>
      (count (fun m => m%3=1 ∧ ¬ Walk.PositiveContent m) n : ℝ) / n) atTop (𝓝 0)) :
    Limits.Density := by
  change Tendsto (fun n : ℕ => (count unitLoss n : ℝ) / n) atTop (𝓝 0) at h
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/6 by positivity)))
  obtain ⟨B,hB⟩ := exists_nat_gt (6/ε)
  let N := max A B
  have approx (n : ℕ) : deviation n ≤ ε/2*n + N := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < N
      · have hi : (count PositiveContent n : ℝ) ≤ n := by
          exact_mod_cast Limits.count_le_index PositiveContent n
        have hn : (n:ℝ) < N := by exact_mod_cast small
        have hx : 0 ≤ (count PositiveContent n : ℝ) := by positivity
        have hy : 0 ≤ ε/2*n := by positivity
        unfold deviation
        rw [abs_le]; constructor <;> linarith
      have hn : 6/ε < (n:ℝ) :=
        hB.trans_le (Nat.cast_le.mpr ((le_max_right A B).trans (not_lt.mp small)))
      have hp : (0:ℝ) < n := lt_trans (by positivity) hn
      have hpn : 0 < n := by exact_mod_cast hp
      have hb : (count unitLoss n : ℝ) < ε/6*n :=
        (div_lt_iff₀ hp).mp (hA n ((le_max_left A B).trans (not_lt.mp small)))
      have t : 3*((n/3:ℕ):ℝ) ≤ n := by exact_mod_cast (show 3*(n/3) ≤ n by omega)
      have tc := mul_le_mul_of_nonneg_left t he.le
      have big := (div_lt_iff₀ he).mp hn
      have step := ih (n/3) (by omega)
      exact (deviation_step n).trans (by linarith)
  obtain ⟨T,hT⟩ := exists_nat_gt (2*N/ε)
  refine ⟨T,fun n hn => ?_⟩
  have hn' := hT.trans_le (Nat.cast_le.mpr hn)
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  have eq : (count PositiveContent n : ℝ) / n - 1/2 =
      ((count PositiveContent n : ℝ) - (n:ℝ)/2) / n := by field_simp; exact .inl (mul_comm _ _)
  rw [Real.dist_eq,eq,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact (approx n).trans_lt (by linarith [(div_lt_iff₀ he).mp hn'])

end
end Cantor
