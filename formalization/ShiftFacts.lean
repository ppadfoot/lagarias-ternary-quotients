import LimitsShifts

/-! The two elementary candidate tests are invariant under ternary
shifts. The extremal first-step carries determine the sharp slope. -/
namespace Cantor

theorem candidate_shift (s m : ℕ) : Candidate (3^s * m) ↔ Candidate m := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, ← ih]
    generalize 3^s * m = n
    rw [Candidate, Candidate, low_three]
    refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
    · have h' := h (k+1)
      rw [pow_succ'] at h'
      omega
    · cases k with
      | zero => rw [pow_zero] at hk ⊢; omega
      | succ k =>
        rw [pow_succ'] at hk ⊢
        have := h k (by omega)
        omega

theorem sporadic_shift (s m : ℕ) : Sporadic (3^s * m) ↔ Sporadic m := by
  rw [Sporadic, Sporadic, candidate_shift, good_shift]

theorem Limits.shifted_sporadic (p : Σ _ : ℕ, ℕ) : Sporadic (Limits.shifted p) :=
  (sporadic_shift p.2 _).mpr (primitive_sporadic p.1)

/-- For Q = 3d all first-step pairs (d,c) in the strict first interval
fit below the line of slope x exactly when x is at least 3/2. -/
theorem slope_sharp (x : ℝ) :
    (∀ k M c d : ℕ, d = 3^k → M = 3*c+1 → 3*d < M → 2*M < 9*d →
      (c:ℝ) ≤ x*d) ↔ 3/2 ≤ x := by
  constructor
  · intro upper
    by_contra! h
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(3-2*x)) (by norm_num : (1:ℝ) < 3)
    have big := (div_lt_iff₀ (by linarith : 0 < 3-2*x)).mp hk
    have e := half_exact (k+1)
    rw [pow_succ'] at e
    have c := upper k (3*half (k+1)+1) (half (k+1)) (3^k) rfl rfl (by omega) (by omega)
    have e' : 2*(half (k+1):ℝ)+1 = 3*3^k := by exact_mod_cast e
    push_cast at c
    linarith
  · intro h k M c d _ hm _ hu
    have t : 2*(c:ℝ) ≤ 3*d := by exact_mod_cast (show 2*c ≤ 3*d by omega)
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)]

end Cantor
