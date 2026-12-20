import DensityUnit
import MetricExact
import Mathlib.Data.Nat.Digits

/-!
The two counting functions in the statements use ordinary base-three
digits, the cardinality of a finite set and Mathlib's dimH on ℤ_[3].
The auxiliary predicates used in the proofs are eliminated here.
-/
namespace Cantor.Lagarias
open Filter Topology MeasureTheory Finset Walk Limits
open scoped Classical
noncomputable section

def ternary (n : ℕ) : Prop := ∀ d ∈ Nat.digits 3 n, d = 0 ∨ d = 1

theorem digits_iff (n : ℕ) : ternary n ↔ Dig n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact iff_of_true (by simp [ternary]) ⟨0,rfl⟩
    have ep := Nat.digits_def' (show 1 < 3 by decide) (show 0 < n by omega)
    have t : ternary n ↔ (n % 3 = 0 ∨ n % 3 = 1) ∧ ternary (n/3) := by
      simp only [ternary,ep,List.forall_mem_cons]
    rw [t,ih _ (by omega)]
    constructor
    · rintro ⟨b,k,hk⟩
      exact ⟨k+1,hk,by omega⟩
    · rintro ⟨k,h⟩
      cases k with
      | zero => exact (hz h).elim
      | succ k =>
        rw [Word] at h
        exact ⟨by omega,k,h.1⟩

def representable (m : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ ternary n ∧ ternary (m*n)

theorem repr_iff {m : ℕ} (hm : 0 < m) : representable m ↔ Good m := by
  simp only [representable, digits_iff, Good, hm, true_and]

def MC (X : ℝ) : ℝ := ((Icc 1 ⌊X⌋₊).filter representable).card
def positive (m : ℕ) := 0 < dimH (padicSet m)
def MH (X : ℝ) : ℝ := ((Icc 1 ⌊X⌋₊).filter positive).card

private theorem eq_count (P Q : ℕ → Prop) (h : ∀ i, 0 < i → (P i ↔ Q i)) (n : ℕ) :
    ((Icc 1 n).filter P).card = count Q n := by
  rw [← Sieve.count_filter]
  simpa only [count, Nat.zero_add, Nat.add_zero] using
    count_agree (P:=P) (R:=Q) (Nat.zero_le n) (fun i hi _ => h i hi)

theorem MC_eq : MC = C := by
  funext X
  unfold MC C
  rw [eq_count _ Good (fun _ h => repr_iff h)]

theorem MH_eq : MH = H := by
  funext X
  unfold MH H
  have eq := eq_count positive PositiveContent
    (fun _ h => padic_positive_iff_content h) ⌊X⌋₊
  exact congrArg Nat.cast eq

/-- Linear bounds and nonexistence of a natural density via an explicit gap. -/
theorem problem_1_10 :
    (∀ X : ℝ, 1 ≤ X → X/8 ≤ MC X ∧
      MC X ≤ 5*X/12 + (Real.log (2*X))^2 / (Real.log 2)^2) ∧
    1/12 ≤ limsup (fun X => MC X / X) atTop - liminf (fun X => MC X / X) atTop := by
  rw [MC_eq]
  exact Limits.theorem_1_1

/-- Density of all multipliers giving positive Hausdorff dimension, with
no hypotheses on orders, primes, packing or sporadic exceptions. -/
theorem problem_1_11 : Tendsto (fun X : ℝ => MH X / X) atTop (𝓝 (1/2)) := by
  rw [MH_eq]
  exact density_real Cantor.density

theorem comparison :
    1/12 ≤ liminf (fun X => (MH X - MC X)/X) atTop ∧
    3/16 ≤ liminf (fun k : ℕ => (MH (edge k)-MC (edge k)) / (edge k)) atTop ∧
    1/6 ≤ limsup (fun X => MC X / MH X) atTop - liminf (fun X => MC X / MH X) atTop := by
  rw [MC_eq,MH_eq]
  exact comparisons Cantor.density

theorem first_interval {m k : ℕ} (h : 3^k ≤ m) (t : 2*m < 3*3^k) :
    (representable m ↔ 0 < dimH (padicSet m)) ∧
    (0 < dimH (padicSet m) ↔ ∃ s r : ℕ, m = 3^s*(3*r+1)) := by
  have hm := Nat.lt_of_lt_of_le (pow3_pos _) h
  rw [repr_iff hm]
  exact padic_coincidence h t

theorem infinitely_many_separations (N : ℕ) :
    ∃ m : ℕ, N < m ∧ m%3 = 1 ∧ ¬ representable m ∧ 0 < dimH (padicSet m) := by
  have big : N < 621*3^(4*N)-20 := by
    induction N with
    | zero => decide
    | succ n ih =>
      have := primitive_increasing (Nat.lt_succ_self n)
      rw [Nat.succ_eq_add_one] at this
      omega
  have pos : 0 < 621*3^(4*N)-20 := by omega
  refine ⟨_,big,primitive_residue N,?_⟩
  rw [repr_iff pos, Nat.pow_mul]
  simpa only [pow_zero,one_mul] using padic_separation N 0

end
end Cantor.Lagarias
