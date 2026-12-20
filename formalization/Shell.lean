import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Real.Basic

namespace Cantor
open Finset

noncomputable def weight (X : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ n ∈ Icc 1 X, if P n then (n : ℝ)⁻¹ else 0

def many (m n : ℕ) : Prop := m < n.primeFactors.card
def repeated (Y n : ℕ) : Prop :=
  (∃ p : ℕ, Y < p ∧ p^2 ∣ n) ∨
  (∃ p : ℕ, 1 < p ∧ p ≤ Y ∧ ∃ a : ℕ, Y^2 ≤ p^a ∧ p^a ∣ n)
def overlap (Y n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ p ≠ q ∧ Y < Nat.gcd (p-1) (q-1)
def slow (Y n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Y < p ∧ ∃ j : ℕ, 0 < j ∧ j^5 ≤ p^2 ∧ 3^j % p = 1

end Cantor
