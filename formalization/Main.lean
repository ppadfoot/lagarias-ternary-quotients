import Band
import Asymptotic

/-!
Public interface for Lagarias's Problem 1.10. All constants are natural
numbers.  The conclusions use the actual quotient predicate, not a hypothesis
about an oracle.  The separate upper bound is in Asymptotic.lean.
-/
namespace Cantor

theorem first_interval : FirstBand := fun {_ _} L R => band L R

/-- Prefix formula for any integer in the first interval. -/
theorem prefix_formula {k r : Nat} (hr : 2*r < 3^k) :
    2*count Good (3^k+r) = 2*count Good (3^k-1) + 2 + r + ones r :=
  count_prefix first_interval hr

theorem three_points (k : Nat) :
    4*count Good (2*3^k) + 1 = 4*count Good (3^k) + 3^k + 2*k :=
  exact_three first_interval k

/-- The two bounds on one scale. -/
theorem linear {n k : Nat} (l : 3^k ≤ n) (u : n < 3*3^k) :
    n + 6 + 2*k*(k+2) ≤ 8*count Good n ∧
    12*count Good n ≤ 5*n + 3*(k+1)^2+4 :=
  ⟨count_lower_scale first_interval l u, count_upper_scale l u⟩

/-- Separation by at least 1/12 on every integer tail. -/
theorem separated (N : Nat) :
    ∃ a b : Nat, N < a ∧ N < b ∧
      a*b + 12*(a*count Good b) ≤ 12*(b*count Good a) :=
  tail_separation first_interval N

/-- A necessary condition for a natural density. For positive a,b this
    says C(a)/a < C(b)/b + 1/m, eventually for each positive m. -/
def CauchyRatios (C : Nat → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N : Nat, ∀ a b : Nat, N < a → N < b →
    m*(b*C a) < a*b + m*(a*C b)

theorem no_density : ¬ CauchyRatios (count Good) := by
  intro h
  obtain ⟨N,hn⟩ := h 12 (by decide)
  obtain ⟨a,b,ha,hb,e⟩ := separated N
  exact Nat.not_lt_of_ge e (hn a b ha hb)

/-- Natural-number formulation of the asymptotic bounds and oscillation. -/
theorem problem_1_10 :
    (∀ n : Nat, 0 < n → n+1 ≤ 8*count Good n) ∧
    (∀ m n : Nat, 3^(max m 7) ≤ n → 12*m*count Good n ≤ (5*m+1)*n) ∧
    (∀ N : Nat, ∃ a b : Nat, N < a ∧ N < b ∧
      a*b + 12*(a*count Good b) ≤ 12*(b*count Good a)) :=
  ⟨count_lower first_interval, fun _ _ h => count_upper_tail h, separated⟩

end Cantor
