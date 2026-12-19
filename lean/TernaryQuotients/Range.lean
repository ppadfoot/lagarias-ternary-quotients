/-
# The two elementary tests (Section 1.1 of the paper)

* every quotient `M ∈ 𝒱` has `ℓ₃(M) = 1`;
* every quotient satisfies `(2/3)·3^e < M < (3/2)·3^e` for some `e` (formula (1.2));
* consequently no quotient lies in a gap `[3^{k+1}/2, 2·3^k]`.
-/
import TernaryQuotients.Basic

namespace TernaryQuotients

/-- Every quotient has least significant nonzero ternary digit `1`. -/
theorem low3_of_mem_V {M : ℕ} (h : M ∈ V) : low3 M = 1 := by
  obtain ⟨hM, N, hN, hND, hMN⟩ := h
  have h1 := low3_of_mem_D (Nat.mul_pos hM hN) hMN
  rw [low3_mul hM hN, low3_of_mem_D hN hND, mul_one] at h1
  rcases low3_pos hM with h2 | h2 <;> simp_all

/-- Leading position: every positive `n` satisfies `3^d ≤ n < 3^(d+1)` for `d = log₃ n`. -/
lemma pow_log_le (n : ℕ) (hn : 0 < n) : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn.ne'

lemma lt_pow_log_succ (n : ℕ) : n < 3 ^ (Nat.log 3 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n

/-- A positive member of `𝒟` with leading position `d` lies in `[3^d, 3^{d+1}/2)`. -/
lemma mem_D_range {n : ℕ} (hn : 0 < n) (h : n ∈ D) :
    3 ^ Nat.log 3 n ≤ n ∧ 2 * n < 3 ^ (Nat.log 3 n + 1) := by
  refine ⟨pow_log_le n hn, ?_⟩
  have := two_mul_add_one_le_of_mem_D h (lt_pow_log_succ n)
  omega

/-- Formula (1.2): every quotient satisfies `(2/3)·3^e < M < (3/2)·3^e` for some `e ≥ 0`,
where `e` is the difference of the leading positions of the numerator and the denominator. -/
theorem range_of_mem_V {M : ℕ} (h : M ∈ V) : ∃ e : ℕ, 2 * 3 ^ e < 3 * M ∧ 2 * M < 3 * 3 ^ e := by
  obtain ⟨hM, N, hN, hND, hMN⟩ := h
  set Z := M * N with hZ
  have hZpos : 0 < Z := Nat.mul_pos hM hN
  obtain ⟨hZ1, hZ2⟩ := mem_D_range hZpos hMN
  obtain ⟨hN1, hN2⟩ := mem_D_range hN hND
  set a := Nat.log 3 Z
  set b := Nat.log 3 N
  have hab : b ≤ a := Nat.log_mono_right (by simpa [hZ] using Nat.le_mul_of_pos_left N hM)
  refine ⟨a - b, ?_, ?_⟩
  · -- `2·3^a ≤ 2Z = 2MN < M·3^{b+1}`
    have key : 2 * 3 ^ (a - b) * 3 ^ b < 3 * M * 3 ^ b := by
      have e1 : 3 ^ (a - b) * 3 ^ b = 3 ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
      have : 2 * Z < M * 3 ^ (b + 1) := by
        rw [hZ]; nlinarith
      calc 2 * 3 ^ (a - b) * 3 ^ b = 2 * 3 ^ a := by rw [mul_assoc, e1]
        _ ≤ 2 * Z := by omega
        _ < M * 3 ^ (b + 1) := this
        _ = 3 * M * 3 ^ b := by ring
    exact Nat.lt_of_mul_lt_mul_right key
  · -- `2M·3^b ≤ 2MN = 2Z < 3^{a+1}`
    have key : 2 * M * 3 ^ b < 3 * 3 ^ (a - b) * 3 ^ b := by
      have e1 : 3 ^ (a - b) * 3 ^ b = 3 ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
      calc 2 * M * 3 ^ b ≤ 2 * M * N := by gcongr
        _ = 2 * Z := by rw [hZ]; ring
        _ < 3 ^ (a + 1) := hZ2
        _ = 3 * 3 ^ (a - b) * 3 ^ b := by rw [mul_assoc, e1, pow_succ']
    exact Nat.lt_of_mul_lt_mul_right key

/-- No quotient lies in the gap `[3^{k+1}/2, 2·3^k]`. -/
theorem not_mem_V_of_gap {M k : ℕ} (h1 : 3 * 3 ^ k ≤ 2 * M) (h2 : M ≤ 2 * 3 ^ k) : M ∉ V := by
  intro hV
  obtain ⟨e, he1, he2⟩ := range_of_mem_V hV
  rcases le_or_gt e k with hek | hek
  · have : 3 ^ e ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hek
    omega
  · have : 3 ^ (k + 1) ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) hek
    rw [pow_succ] at this
    omega

/-- Quotients avoid the real obstruction set. -/
lemma not_mem_Oinf_of_mem_V {M : ℕ} (h : M ∈ V) : M ∉ Oinf := by
  rintro ⟨-, j, h1, h2⟩; exact not_mem_V_of_gap h1 h2 h

/-- Quotients avoid the local obstruction set. -/
lemma not_mem_O3_of_mem_V {M : ℕ} (h : M ∈ V) : M ∉ O3 := by
  rintro ⟨-, h2⟩; rw [low3_of_mem_V h] at h2; simp at h2

end TernaryQuotients
