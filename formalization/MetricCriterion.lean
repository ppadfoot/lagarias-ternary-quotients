import MetricBudget

/-! No finite automaton is needed for either direction of the criterion. -/
noncomputable section
namespace Cantor.Walk
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PrefixTree
variable {E : Set Ternary} {k : ℕ} {d : ℝ≥0}

theorem budget_of_dimH_gt (h : (d:ℝ≥0∞) < dimH E) (hk : (rho^k)^(d:ℝ)*2 ≤ 1) :
    ∃ l, Budget E l k := by
  have large : 1 < μH[(d:ℝ)] E := (hausdorffMeasure_of_lt_dimH h).symm ▸ ENNReal.one_lt_top
  rw [hausdorffMeasure_apply,lt_iSup_iff] at large
  obtain ⟨z,hz⟩ := large
  obtain ⟨pos,hi⟩ := lt_iSup_iff.mp hz
  obtain ⟨l,hl⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one rho_lt).eventually
    (gt_mem_nhds pos)).exists
  refine ⟨l,?_⟩
  intro U r cover agree
  let A (i : ℕ) : Set Ternary := {x | U i x.digit}
  have sub : E ⊆ ⋃ i, A i := fun x hx => mem_iUnion.mpr (cover x.digit hx)
  have bd (i : ℕ) : EMetric.diam (A i) ≤ rho^(k*r i) ∧ EMetric.diam (A i) ≤ z := by
    have le : EMetric.diam (A i) ≤ rho^(l+k*r i) := by
      apply EMetric.diam_le
      intro x hx y hy
      by_cases e : x.digit = y.digit
      · rw [Ternary.ext e, edist_self]; exact zero_le _
      have ge : l+k*r i ≤ PiNat.firstDiff x.digit y.digit :=
        le_of_not_gt fun lt => PiNat.apply_firstDiff_ne e (agree i _ _ hx hy _ lt)
      rw [edist_dist, Ternary.dist_split (fun _ t => PiNat.apply_eq_of_lt_firstDiff t)
        (PiNat.apply_firstDiff_ne e),ENNReal.ofReal_pow (by norm_num)]
      exact pow_le_pow_of_le_one (zero_le _) rho_lt.le ge
    exact ⟨le.trans (pow_le_pow_of_le_one (zero_le _) rho_lt.le (by omega)),
      (le.trans (pow_le_pow_of_le_one (zero_le _) rho_lt.le (Nat.le_add_right _ _))).trans
        (le_of_lt hl)⟩
  let w (i : ℕ) := ((rho^k)^(d:ℝ))^(r i)
  have big : 1 < ∑' i, w i := by
    refine hi.trans_le (iInf_le_of_le A (iInf_le_of_le sub
      (iInf_le_of_le (fun i => (bd i).2) (ENNReal.tsum_le_tsum ?_))))
    intro i
    refine iSup_le fun _ => ?_
    have le := ENNReal.rpow_le_rpow (bd i).1 d.coe_nonneg
    rw [pow_mul, ← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul_natCast] at le
    exact le
  rw [ENNReal.tsum_eq_iSup_nat,lt_iSup_iff] at big
  obtain ⟨N,hN⟩ := big
  let D := (Finset.range N).sup r
  have b (i : ℕ) (hi : i ∈ Finset.range N) : r i ≤ D := Finset.le_sup hi
  refine ⟨N,D,fun i hi => b i (Finset.mem_range.mpr hi),?_⟩
  have e (n : ℕ) : sumTo (fun i => 2^(D-r i)) n = ∑ i ∈ Finset.range n, 2^(D-r i) := by
    induction n with
    | zero => simp [sumTo]
    | succ n ih => rw [sumTo,Finset.sum_range_succ,ih]
  rw [e]
  have result : (2:ℝ≥0∞)^D ≤ ∑ i ∈ Finset.range N, (2:ℝ≥0∞)^(D-r i) := by
    have low := mul_le_mul_left' hN.le ((2:ℝ≥0∞)^D)
    rw [mul_one, Finset.mul_sum] at low
    refine low.trans (Finset.sum_le_sum fun i hi => ?_)
    change (2:ℝ≥0∞)^D * ((rho^k)^(d:ℝ))^(r i) ≤ _
    rw [← Nat.sub_add_cancel (b i hi),pow_add,mul_assoc,← mul_pow,mul_comm (2:ℝ≥0∞)]
    simpa [Nat.sub_add_cancel (b i hi)] using
      (mul_le_mul_left' (pow_le_one₀ (zero_le _) hk (n:=r i)) ((2:ℝ≥0∞)^(D-r i)))
  exact_mod_cast result

theorem positive_iff_integer_test (E : Set Ternary) :
    0 < dimH E ↔ ∃ l k : ℕ, 0 < k ∧ Budget E l k := by
  constructor
  · intro h
    obtain ⟨d,hp,hl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have p : 0 < (1:ℝ≥0∞)/2 := ENNReal.div_pos one_ne_zero (by norm_num)
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
      ((tiny (ENNReal.coe_pos.mp hp)).eventually (gt_mem_nhds p))).exists
    obtain ⟨l,cover⟩ := budget_of_dimH_gt hl
      ((ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mp (le_of_lt hk'))
    exact ⟨l,k,hk,cover⟩
  · rintro ⟨l,k,hk,b⟩
    obtain ⟨s,hs⟩ := root_exists hk hk
    have u : 0 < (rho^l)^(s:ℝ) :=
      ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (pow_ne_zero _ rho_pos.ne')) s.coe_nonneg
    exact (ENNReal.coe_pos.mpr hs.1).trans_le (le_dimH_of_hausdorffMeasure_ne_zero
      ((ENNReal.div_pos u.ne' (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).trans_le (b.measure hk hs)).ne')

end Cantor.Walk
