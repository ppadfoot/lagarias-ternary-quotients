import Upper

/-! A rational tail bound on the density, entirely in natural numbers. -/

namespace Cantor

private def remainder (k : Nat) := 3 * (k+1)^2 + 4

private theorem remainder_double {k : Nat} (h : 7 ≤ k) :
    remainder (k+1) ≤ 2 * remainder k := by
  simp only [remainder, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have hk := Nat.mul_le_mul_right k h
  omega

private theorem remainder_small {k : Nat} (h : 7 ≤ k) :
    k * remainder k ≤ 3^k := by
  induction h with
  | refl => decide
  | @step k h ih =>
    have h₁ := Nat.mul_le_mul_left (k+1) (remainder_double h)
    change 7 ≤ k at h
    have h₂ := Nat.mul_le_mul_right (remainder k) (show (k+1)*2 ≤ 3*k by omega)
    rw [← Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc 3] at h₂
    rw [Nat.pow_succ']
    exact Nat.le_trans h₁ (Nat.le_trans h₂ (Nat.mul_le_mul_left 3 ih))

/-- For every positive integer m, all n ≥ 3^(max m 7) have
    count Good n / n ≤ 5/12 + 1/(12m). No real arithmetic is used. -/
theorem count_upper_tail {m n : Nat} (hn : 3^(max m 7) ≤ n) :
    12 * m * count Good n ≤ (5 * m + 1) * n := by
  obtain ⟨k, l, u⟩ := choose_scale n (Nat.lt_of_lt_of_le (pow3_pos _) hn)
  have hk : max m 7 ≤ k := by
    apply Nat.le_of_not_lt
    intro he
    have h := Nat.pow_le_pow_right (n:=3) (by decide)
      (show k+1 ≤ max m 7 by omega)
    rw [Nat.pow_succ'] at h
    omega
  have he : m * remainder k ≤ n := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show m ≤ k by omega))
      (Nat.le_trans (remainder_small (by omega)) l)
  have ht := Nat.mul_le_mul_left m (count_upper_scale l u)
  change m * (12 * count Good n) ≤ m * (5*n + 3 * (k+1)^2 + 4) at ht
  rw [Nat.add_assoc, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm m 5] at ht
  rw [Nat.mul_assoc 12, Nat.add_mul, Nat.mul_assoc 5, Nat.one_mul]
  unfold remainder at he
  omega

end Cantor
