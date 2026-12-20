import PackBound
import Loss
import Slow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Tauto

/-! The shell estimate gives a single uniform bound for all cutoffs.
In particular its high-denominator tail is uniformly small. -/
namespace Cantor
open Finset Filter Topology
open scoped Classical
noncomputable section

def edgeX (m : ℕ) : ℕ := 3^(3*m^4)
def errorX (m : ℕ) : ℝ :=
  let H := (harmonic (3^(3*m^4)) : ℝ)
  H^2/2^m + 2*H/3^(5*m) + H^3/3^(5*m) + 162*H/3^m + (1/2:ℝ)^m

theorem error_nonnegative (m : ℕ) : 0 ≤ errorX m := by
  have hh := harmonic_pos_real (3^(3*m^4))
  unfold errorX
  dsimp only
  positivity

theorem shell_loss (m : ℕ) (hm : 100 ≤ m) :
    weight (edgeX m) (fun d => edgeX (m-1) < d ∧ CantorDen d) ≤ errorX m := by
  let X := edgeX m
  let Y : ℕ := 3^(5*m)
  let A := many m
  let B := repeated Y
  let C := overlap Y
  let D := slow Y
  let E := fun d => edgeX (m-1) < d ∧ CantorDen d ∧ ¬ A d ∧ ¬ B d ∧ ¬ C d ∧ ¬ D d
  let U := fun d => A d ∨ B d ∨ C d ∨ D d ∨ E d
  have hu : weight X (fun d => edgeX (m-1) < d ∧ CantorDen d) ≤ weight X U := by
    apply weight_mono
    intro n _ _ h
    unfold U E
    tauto
  have hy : 0 < Y := Nat.pow_pos (by decide)
  have ha := loss_many X m
  have hb : weight X B ≤ 2*(harmonic X : ℝ)/3^(5*m) := by
    simpa only [B,Y,Nat.cast_pow,Nat.cast_ofNat] using loss_repeated X Y hy
  have hc : weight X C ≤ (harmonic X : ℝ)^3/3^(5*m) := by
    simpa only [C,Y,Nat.cast_pow,Nat.cast_ofNat] using loss_overlap X Y hy
  have hd : weight X D ≤ 162*(harmonic X : ℝ) / 3^m := loss_slow X m (by omega)
  have he : weight X E ≤ (1/2:ℝ)^m := pack_good m hm
  refine hu.trans ?_
  unfold U
  have hde := (weight_or X D E).trans (add_le_add hd he)
  have hcde := (weight_or X C (fun n => D n ∨ E n)).trans (add_le_add hc hde)
  have hbcde := (weight_or X B (fun n => C n ∨ D n ∨ E n)).trans (add_le_add hb hcde)
  refine ((weight_or X A _).trans (add_le_add ha hbcde)).trans ?_
  unfold errorX X edgeX
  dsimp only
  exact le_of_eq (by ring)

theorem weight_filter (X : ℕ) (P : ℕ → Prop) :
    weight X P = ∑ n ∈ (Icc 1 X).filter P, (n:ℝ)⁻¹ := by
  rw [weight, sum_filter]

theorem weight_cut (P : ℕ → Prop) (X Y : ℕ) :
    weight X P ≤ weight Y P + weight X (fun n => Y < n ∧ P n) := by
  let small := fun n => n ≤ Y ∧ P n
  have h : weight X P ≤ weight X (fun n => small n ∨ (Y < n ∧ P n)) := by
    apply weight_mono
    intro n _ _ hp
    rcases le_or_gt n Y with a|a
    · exact .inl ⟨a,hp⟩
    · exact .inr ⟨a,hp⟩
  apply h.trans
  refine (weight_or X small _).trans (add_le_add_right ?_ _)
  rw [weight_filter, weight_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter,mem_Icc,small] at hn ⊢
    exact ⟨⟨hn.1.1,hn.2.1⟩,hn.2.2⟩
  · intro i _ _
    positivity

theorem edgeX_mono (m : ℕ) : m ≤ edgeX m := by
  have h : m ≤ m^4 := Nat.le_self_pow (by decide) m
  exact le_trans (show m ≤ 3*m^4 by omega) (Nat.lt_pow_self (by decide : 1 < 3)).le

theorem weight_index {P : ℕ → Prop} {X Y : ℕ} (h : X ≤ Y) : weight X P ≤ weight Y P := by
  unfold weight
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
  intro i _ _
  split <;> positivity

end
end Cantor
