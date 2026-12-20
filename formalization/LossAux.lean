import Shell
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary divisor counting and the inverse-square tail estimate. -/
namespace Cantor
open Finset

/-- Distinct subsets of the prime divisors give distinct divisors. -/
theorem many_divisors {m n : ℕ} (hn : 0 < n) (ha : many m n) : 2^m ≤ n.divisors.card := by
  have hp (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) h)
  calc
    2^m ≤ 2^n.primeFactors.card := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ha)
    _ = n.primeFactors.powerset.card := (card_powerset _).symm
    _ ≤ n.divisors.card := by
      apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
      · intro s hs
        exact Nat.mem_divisors.mpr
          ⟨dvd_trans (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs))
            (Nat.prod_primeFactors_dvd n), hn.ne'⟩
      · intro s hs t ht he
        exact (hp s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hp t ht))

/-- Finite telescoping avoids any theorem about convergence of zeta series. -/
theorem inverse_square_bound (X Y : ℕ) (hY : 0 < Y) :
    (∑ p ∈ Ioc Y X, ((p : ℝ)^2)⁻¹) ≤ (Y : ℝ)⁻¹ := by
  by_cases h : Y ≤ X
  · have aux : (∑ p ∈ Ioc Y X, ((p : ℝ)^2)⁻¹) ≤ (Y : ℝ)⁻¹ - (X : ℝ)⁻¹ := by
      induction X, h using Nat.le_induction with
      | base => simp
      | succ n le ih =>
        rw [sum_Ioc_succ_top le]
        have hn : (0 : ℝ) < n := by exact_mod_cast hY.trans_le le
        have h1 : (0 : ℝ) < n+1 := by positivity
        have h2 : (((n : ℝ)+1)^2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n : ℝ)+1)⁻¹ := by
          field_simp
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        push_cast
        linarith only [ih,h2]
    exact aux.trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

end Cantor
