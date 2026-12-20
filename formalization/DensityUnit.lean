import LossSeries
import Sieve13
import DensityLift

/-! No exceptional-set bound is assumed. The sieve weights, the rough divisor
and the construction of the binary code are applied to the same M+1. -/
namespace Cantor
open Finset Filter Topology
open scoped Classical
noncomputable section

def badMultiple (T q : ℕ) := ∃ d : ℕ, T < d ∧ CantorDen d ∧ d ∣ q

private theorem multiples_le (X d : ℕ) (hd : 1 ≤ d) :
    count (fun n => d ∣ n) X ≤ X / d := by
  rw [Sieve.count_filter]
  have e : #(Icc 1 (X/d)) = X/d := by simp
  refine le_trans ?_ e.le
  apply card_le_card_of_injOn (fun a => a/d)
  · intro a ha
    simp only [mem_filter,mem_Icc] at ha
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha.1.1 ha.2) hd,
      Nat.div_le_div_right ha.1.2⟩
  · intro a ha b hb he
    simp only [mem_coe,mem_filter] at ha hb
    exact (Nat.mul_div_cancel' ha.2).symm.trans ((congrArg (d * ·) he).trans
      (Nat.mul_div_cancel' hb.2))

theorem multiple_estimate (T X : ℕ) :
    (count (badMultiple T) X : ℝ) ≤ X * weight X (fun d => T < d ∧ CantorDen d) := by
  let P := fun d => T < d ∧ CantorDen d
  let S := (Icc 1 X).filter P
  let f := fun d : ℕ => (Icc 1 X).filter (fun n => d ∣ n)
  have he (d : ℕ) : #(f d) = count (fun n => d ∣ n) X := by
    rw [Sieve.count_filter]
    unfold f
    congr 1
    ext; simp
  have b : count (badMultiple T) X ≤ ∑ d ∈ S, count (fun n => d ∣ n) X := by
    rw [Sieve.count_filter]
    refine le_trans (b:=#(S.biUnion f)) (card_le_card ?_) ?_
    · intro q hq
      obtain ⟨iq,d,ht,hc,hdiv⟩ := mem_filter.mp hq
      have hd : d ≤ X := (Nat.le_of_dvd (mem_Icc.mp iq).1 hdiv).trans (mem_Icc.mp iq).2
      have h' : d ∈ S := by
        simp only [S,P,mem_filter,mem_Icc]
        exact ⟨⟨by omega,hd⟩,ht,hc⟩
      exact mem_biUnion.mpr ⟨d,h',mem_filter.mpr ⟨iq,hdiv⟩⟩
    · exact card_biUnion_le.trans (le_of_eq (sum_congr rfl fun d _ => he d))
  refine (Nat.cast_le.mpr b).trans ?_
  rw [Nat.cast_sum]
  have eq' : weight X P = ∑ d ∈ S, (d:ℝ)⁻¹ := by
    rw [weight_filter]
    congr 1
    ext; simp [S]
  rw [eq',mul_sum]
  refine sum_le_sum ?_
  intro d hd
  rw [← div_eq_mul_inv]
  exact (Nat.cast_le.mpr (multiples_le X d (mem_Icc.mp (mem_filter.mp hd).1).1)).trans
    Nat.cast_div_le

theorem bad_inclusion (T X : ℕ) :
    count unitLoss X ≤ count (Sieve.Missing T) (X+1) + count (badMultiple T) (X+1) := by
  have bad (m : ℕ) (h : unitLoss m) : Sieve.Missing T (m+1) ∨ badMultiple T (m+1) := by
    by_cases hr : Sieve.Missing T (m+1)
    · exact .inl hr
    right
    by_contra hb
    obtain ⟨g,hg,hdiv,rough⟩ := Classical.byContradiction (fun hh => hr hh)
    exact h.2 (Walk.content_of_code (Walk.code_of_sieve (T:=T) h.1 hg hdiv rough
      fun d hd hq => le_of_not_gt fun h' => hb ⟨d,h',hd,hq⟩))
  rw [Sieve.count_filter,Sieve.count_filter,Sieve.count_filter]
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card_of_injOn (fun m => m+1)
  · intro m hm
    obtain ⟨hi,h⟩ := mem_filter.mp hm
    have hu : m+1 ∈ Icc 1 (X+1) := mem_Icc.mpr ⟨by omega,Nat.succ_le_succ (mem_Icc.mp hi).2⟩
    rcases bad m h with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,h'⟩)
  · exact fun _ _ _ _ e => Nat.succ.inj e

/-- Density zero among all integers of unit multipliers missed by the test. -/
theorem unit_density_zero :
    Tendsto (fun n : ℕ => (count unitLoss n : ℝ) / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => lt_of_lt_of_le ha (by positivity)
  intro ε he
  have he4 : 0 < ε/4 := by positivity
  obtain ⟨T,ht,tiny⟩ := finite_tail he4
  have h := (Sieve.main T ht).comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually (gt_mem_nhds he4),eventually_ge_atTop (1:ℕ)] with X hx h1
  have a : (1:ℝ) ≤ X := by exact_mod_cast h1
  have b : (0:ℝ) < X := by linarith
  have y : (0:ℝ) < ↑(X+1) := by positivity
  have hx' : (count (Sieve.Missing T) (X+1) : ℝ) < ε/4 * ↑(X+1) := (div_lt_iff₀ y).mp hx
  have he' := (multiple_estimate T (X+1)).trans_lt (mul_lt_mul_of_pos_left (tiny (X+1)) y)
  have hi : (count unitLoss X : ℝ) ≤
      (count (Sieve.Missing T) (X+1) : ℝ) + (count (badMultiple T) (X+1) : ℝ) := by
    exact_mod_cast bad_inclusion T X
  apply (div_lt_iff₀ b).mpr
  push_cast at hx' he'
  nlinarith
/-- The asserted density holds with no hypotheses on the exceptional set. -/
theorem density : Limits.Density := density_of_unit_loss unit_density_zero

end
end Cantor
