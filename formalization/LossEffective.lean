import Tail
import HarmonicShell

/-! Effective uniform tail by finite induction over shells. -/
namespace Cantor
open Finset

/-- Beyond 3^(3m⁴), the total harmonic weight of all cycle denominators
through any cutoff X is at most (3/4)^m. -/
theorem effective_denominator_tail (m X : ℕ) (hm : 200 ≤ m) :
    weight X (fun d => 3^(3*m^4) < d ∧ CantorDen d) ≤ (3/4:ℝ)^m := by
  let P := fun d => edgeX m < d ∧ CantorDen d
  have bound (n : ℕ) (h : m ≤ n) :
      weight (edgeX n) P + (3/4:ℝ)^n ≤ (3/4:ℝ)^m := by
    induction n, h using Nat.le_induction with
    | base =>
      have empty : weight (edgeX m) P = 0 := by
        unfold weight
        apply sum_eq_zero
        intro d hd
        exact if_neg (fun h => (not_lt.mpr (mem_Icc.mp hd).2) h.1)
      rw [empty,zero_add]
    | succ n le ih =>
      have loss : weight (edgeX (n+1)) (fun d => edgeX n < d ∧ P d) ≤
          (3/4:ℝ)^(n+1) / 3 := by
        refine le_trans ?_ ((shell_loss (n+1) (by omega)).trans (geometric_error _ (by omega)))
        exact weight_mono fun d _ _ hd => ⟨hd.1,hd.2.2⟩
      have step := (weight_cut P (edgeX (n+1)) (edgeX n)).trans (add_le_add le_rfl loss)
      rw [pow_succ] at step ⊢
      linarith only [step,ih]
  let n := max X m
  have le : X ≤ edgeX n := (le_max_left X m).trans (edgeX_mono n)
  exact (weight_index le).trans ((le_add_of_nonneg_right (by positivity)).trans
    (bound n (le_max_right X m)))

end Cantor
