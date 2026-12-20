import LossEffective

/-! The denominator summability lemma with its original index set. -/
namespace Cantor
open Finset

/-- The sum of reciprocals over all forced-cycle denominators converges. -/
theorem cantor_den_summable :
    Summable (fun d : {d : ℕ // CantorDen d} => (d.val : ℝ)⁻¹) := by
  classical
  let S := {n : ℕ | CantorDen n}
  let f := fun n : ℕ => (n : ℝ)⁻¹
  apply (summable_subtype_iff_indicator (s:=S) (f:=f)).mpr
  rw [← summable_nat_add_iff 1]
  let B := weight (edgeX 200) CantorDen + (3/4:ℝ)^200
  have hB (X : ℕ) : weight X CantorDen ≤ B :=
    (weight_cut CantorDen X (edgeX 200)).trans
      (add_le_add le_rfl (effective_denominator_tail 200 X le_rfl))
  apply summable_of_sum_range_le (c:=B)
  · intro n
    rw [Set.indicator_apply]
    unfold f; split <;> positivity
  intro n
  rw [range_eq_Ico,sum_Ico_add' (S.indicator f) _ _ 1, Nat.zero_add, Nat.Ico_succ_right]
  refine le_trans (le_of_eq ?_) (hB n)
  rw [weight]
  apply sum_congr rfl
  intro i _
  by_cases h : CantorDen i <;> simp [S, Set.indicator, h, f]

/-- A fixed cutoff works simultaneously for every finite counting range. -/
theorem finite_tail {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ X, weight X (fun d => T < d ∧ CantorDen d) < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds he))
  let m := max N 200
  have hm : 200 ≤ m := le_max_right _ _
  have ht : 3 ≤ edgeX m := (show 3 ≤ m by omega).trans (edgeX_mono m)
  exact ⟨edgeX m,ht,fun X => (effective_denominator_tail m X hm).trans_lt
    (hN m (le_max_left N 200))⟩

end Cantor
