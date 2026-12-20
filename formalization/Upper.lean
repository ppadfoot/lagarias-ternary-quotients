import Counting

/-!
The upper bound uses only the low-digit test and the gap.
For each k the peak is at D = floor (3^(k+1)/2).
The bound is exact for integers passing both elementary tests at D.
-/
namespace Cantor

private theorem peak_step {k n : Nat}
    (h : 12 * count Good (half (k+1)) ≤ 5 * half (k+1) + 3 * (k+1)^2 + 4)
    (l : 2 * 3^k ≤ n) :
    12 * count Good n + half (k+2) ≤ 6 * (n + ones n) + 3 * (k+1)^2 + 1 := by
  have t := count_incr l
  rw [count_gap] at t
  have a := count_low (2 * 3^k)
  rw [ones_twice] at a
  have b := count_low n
  have d := half_exact (k+1)
  have e := half_exact (k+2)
  rw [Nat.pow_succ'] at d
  rw [Nat.pow_succ', Nat.pow_succ'] at e
  omega

private theorem peak_increment (k : Nat) :
    3 * (k+1+1)^2 = 3 * (k+1)^2 + 6 * k + 9 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem count_peak (k : Nat) :
    12 * count Good (half (k+1)) ≤ 5 * half (k+1) + 3 * (k+1)^2 + 4 := by
  induction k with
  | zero =>
    have h := count_le (P := Good) (R := Low) (fun _ => good_low) (half 1)
    have t := count_low (half 1)
    rw [ones_half] at t
    have d : half 1 = 1 := rfl
    rw [show 0 + 1 = (1:Nat) by rfl]
    omega
  | succ k ih =>
    have d := half_exact (k+2)
    rw [Nat.pow_succ', Nat.pow_succ'] at d
    have t := peak_step (n := half (k+2)) ih (by omega)
    rw [ones_half] at t
    rw [peak_increment]
    rw [show k + 1 + 1 = k + 2 by rfl] at *
    omega

/-- After the gap, the slope bound offsets even the worst digit-count error. -/
private theorem digitSlack (k : Nat) : 12 * k ≤ 3 * 3^k + 7 := by
  cases k with
  | zero => decide
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 3^(k+1) ≥ 3 := by
        rw [Nat.pow_succ]
        have := pow3_pos k
        omega
      rw [Nat.pow_succ 3 (k+1)]
      omega

theorem count_upper_scale {k n : Nat} (l : 3^k ≤ n) (u : n < 3*3^k) :
    12 * count Good n ≤ 5 * n + 3 * (k+1)^2 + 4 := by
  have peak := count_peak k
  by_cases r : 2 * 3^k ≤ n
  · have t := peak_step peak r
    have h := ones_right r u
    have s := digitSlack k
    have d := half_exact (k+2)
    rw [Nat.pow_succ', Nat.pow_succ'] at d
    omega
  by_cases m : half (k+1) ≤ n
  · have t := count_ge (P := Good) (show n ≤ 2 * 3^k by omega)
    rw [count_gap] at t
    omega
  cases k with
  | zero => simp [half] at l m; omega
  | succ k =>
    rw [Nat.pow_succ'] at l
    have t := peak_step (n := n) (count_peak k) (by omega)
    have h := ones_bound (k := k+2) (n:=n) (by rw [Nat.pow_succ']; exact u)
    rw [peak_increment]
    rw [show k + 1 + 1 = k + 2 by rfl] at *
    omega

end Cantor
