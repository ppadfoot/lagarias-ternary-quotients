import Counting
import Delay

/-! The two elementary obstructions do not account for any member
of the strictly increasing family excluded by the four-digit argument. -/
namespace Cantor

theorem primitive_residue (k : Nat) :
    (621*3^(4*k)-20)%3 = 1 := by
  have hp : 1 ≤ 3^(4*k) := Nat.pow_pos (by decide)
  omega

theorem primitive_band (k : Nat) :
    2*3^(4*k+5) < 621*3^(4*k)-20 ∧ 621*3^(4*k)-20 < 3^(4*k+6) := by
  have hp : 1 ≤ 3^(4*k) := Nat.pow_pos (by decide)
  rw [Nat.pow_add, Nat.pow_add]
  omega

theorem primitive_sporadic (k : Nat) : Sporadic (621*3^(4*k)-20) := by
  refine ⟨⟨?_,?_⟩, Delay.sporadic k⟩
  · have hr := primitive_residue k
    exact (low_unit (by omega)).mpr hr
  · intro j h
    obtain ⟨l,u⟩ := primitive_band k
    by_cases hj : j ≤ 4*k+5
    · have := Nat.pow_le_pow_right (by decide : 0 < 3) hj
      omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4*k+6 ≤ j)
      omega

theorem primitive_increasing {i j : Nat} (h : i < j) :
    621*3^(4*i)-20 < 621*3^(4*j)-20 := by
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr (by omega : 4*i < 4*j)
  omega

theorem primitive_unbounded (N : Nat) :
    ∃ m : Nat, N < m ∧ m%3 = 1 ∧ Sporadic m := by
  refine ⟨621*3^(4*N)-20,?_,primitive_residue N,primitive_sporadic N⟩
  induction N with
  | zero => decide
  | succ n ih =>
    have := primitive_increasing (Nat.lt_succ_self n)
    rw [Nat.succ_eq_add_one] at this
    omega

end Cantor
