/-
# Counting across scales (Section 3): Theorem 1.1

* formula (3.1): `A(n) = (n + u(n))/2`;
* Proposition 3.1: the exact count in a first interval;
* the lower bound `M_C(X) ≥ X/8`;
* Proposition 3.2: the exact count of `𝒱 ∪ ℱ` and the upper bound
  `M_C(X) ≤ 5X/12 + O(log²(2X))`;
* the three-point identity (3.3) and the oscillation `limsup f - liminf f ≥ 1/12`.
-/
import TernaryQuotients.FirstInterval
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace TernaryQuotients

open Finset Filter Topology

/-- The counting function `M_C(X) = #(𝒱 ∩ [1, X])` for real `X`. -/
noncomputable def MC (X : ℝ) : ℕ := cnt V ⌊X⌋₊

/-- The exceptional counting function `S(X) = #(ℱ ∩ [1, X])`. -/
noncomputable def SF (X : ℝ) : ℕ := cnt F ⌊X⌋₊

/-! ## The digit count `u` and the function `A` -/

/-- `u(n)`: the number of digits `1` in the ternary expansion of `n`. -/
def u (n : ℕ) : ℕ := (Nat.digits 3 n).count 1

/-- The set of positive integers with least significant nonzero ternary digit `1`. -/
def L1 : Set ℕ := {r | low3 r = 1}

/-- `A(n) = #{1 ≤ r ≤ n : ℓ₃(r) = 1}`. -/
noncomputable def A (n : ℕ) : ℕ := cnt L1 n

lemma u_three_mul_add (m r : ℕ) (hr : r < 3) :
    u (3 * m + r) = u m + if r = 1 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos (3 * m + r) with h | h
  · have : m = 0 := by omega
    have : r = 0 := by omega
    subst_vars; simp [u]
  · rw [u, Nat.digits_def' (by norm_num) h]
    have h1 : (3 * m + r) % 3 = r := by omega
    have h2 : (3 * m + r) / 3 = m := by omega
    rw [h1, h2, List.count_cons, u]
    congr 1
    by_cases hr1 : r = 1 <;> simp [hr1]

lemma u_rep (n : ℕ) : u (rep n) = n := by
  induction n with
  | zero => simp [u, rep]
  | succ n ih =>
    rw [rep, show 1 + 3 * rep n = 3 * rep n + 1 by ring, u_three_mul_add _ _ (by norm_num), ih]
    simp

lemma u_two_mul_pow (j : ℕ) : u (2 * 3 ^ j) = 0 := by
  induction j with
  | zero => simp [u]
  | succ j ih =>
    rw [pow_succ, show 2 * (3 ^ j * 3) = 3 * (2 * 3 ^ j) + 0 by ring,
      u_three_mul_add _ _ (by norm_num), ih]
    simp

lemma u_lt {n k : ℕ} (hn : n < 3 ^ k) : u n ≤ k := by
  induction k generalizing n with
  | zero => simp at hn; subst hn; simp [u]
  | succ k ih =>
    rw [← Nat.div_add_mod n 3, u_three_mul_add _ _ (Nat.mod_lt _ (by norm_num))]
    have := ih (n := n / 3) (by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hn; exact hn)
    split_ifs <;> omega

lemma A_succ (n : ℕ) : A (n + 1) = A n + if low3 (n + 1) = 1 then 1 else 0 := by
  classical
  by_cases h : low3 (n + 1) = 1
  · have : n + 1 ∈ L1 := h
    rw [A, A, cnt_succ, if_pos this, if_pos h]
  · have : n + 1 ∉ L1 := h
    rw [A, A, cnt_succ, if_neg this, if_neg h]

lemma A_three_mul (m : ℕ) : A (3 * m) = m + A m := by
  induction m with
  | zero => simp [A, cnt_zero]
  | succ m ih =>
    have e1 : low3 (3 * m + 1) = 1 := by rw [low3_of_mod (by omega)]; omega
    have e2 : low3 (3 * m + 2) = 2 := by rw [low3_of_mod (by omega)]; omega
    have e3 : low3 (3 * m + 3) = low3 (m + 1) := by
      rw [show 3 * m + 3 = 3 * (m + 1) by ring, low3_three_mul (by omega)]
    have s1 : A (3 * m + 1) = A (3 * m) + 1 := by rw [A_succ, e1]; simp
    have s2 : A (3 * m + 2) = A (3 * m + 1) := by
      rw [show 3 * m + 2 = (3 * m + 1) + 1 by ring, A_succ, show 3 * m + 1 + 1 = 3 * m + 2 by ring,
        e2]; simp
    have s3 : A (3 * m + 3) = A (3 * m + 2) + if low3 (m + 1) = 1 then 1 else 0 := by
      rw [show 3 * m + 3 = (3 * m + 2) + 1 by ring, A_succ, show 3 * m + 2 + 1 = 3 * m + 3 by ring,
        e3]
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, s3, s2, s1, ih, A_succ m]
    ring

lemma A_three_mul_add_one (m : ℕ) : A (3 * m + 1) = m + A m + 1 := by
  rw [A_succ, A_three_mul, low3_of_mod (by omega), show (3 * m + 1) % 3 = 1 by omega]; simp

lemma A_three_mul_add_two (m : ℕ) : A (3 * m + 2) = m + A m + 1 := by
  rw [show 3 * m + 2 = (3 * m + 1) + 1 by ring, A_succ, A_three_mul_add_one,
    low3_of_mod (by omega), show (3 * m + 1 + 1) % 3 = 2 by omega]; simp

/-- Formula (3.1): `2 A(n) = n + u(n)`. -/
theorem two_mul_A (n : ℕ) : 2 * A n = n + u n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [A, cnt_zero, u]
    · obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
        ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
      have hm := ih m (by omega)
      rw [u_three_mul_add m r hr]
      interval_cases r
      · simp [A_three_mul]; omega
      · rw [A_three_mul_add_one]; simp; omega
      · rw [A_three_mul_add_two]; simp; omega

lemma A_mono {m n : ℕ} (h : m ≤ n) : A m ≤ A n := cnt_mono _ h

/-! ## Proposition 3.1 -/

lemma low3_pow_add {k r : ℕ} (hr0 : 0 < r) (hr : r < 3 ^ k) : low3 (3 ^ k + r) = low3 r := by
  induction k generalizing r with
  | zero => simp at hr; omega
  | succ k ih =>
    by_cases h3 : r % 3 = 0
    · obtain ⟨r', rfl⟩ : 3 ∣ r := Nat.dvd_of_mod_eq_zero h3
      rw [pow_succ', ← mul_add, low3_three_mul (by positivity), low3_three_mul (by omega)]
      exact ih (by omega) (by rw [pow_succ'] at hr; omega)
    · have : (3 ^ (k + 1) + r) % 3 = r % 3 := by rw [pow_succ']; omega
      rw [low3_of_mod (by omega), low3_of_mod h3, this]

lemma pow_mem_V (k : ℕ) : 3 ^ k ∈ V :=
  ⟨by positivity, 1, by norm_num, one_mem_D, by simpa using pow_mem_D k⟩

/-- **Proposition 3.1.** For `Q = 3^k` and `0 ≤ R ≤ (Q-1)/2`,
`M_C(Q + R) - M_C(Q - 1) = 1 + (R + u(R))/2`, i.e. `= 1 + A(R)`. -/
theorem cnt_first_interval (k R : ℕ) (hR : 2 * R + 1 ≤ 3 ^ k) :
    cnt V (3 ^ k + R) = cnt V (3 ^ k - 1) + 1 + A R := by
  classical
  have hQ : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  induction R with
  | zero =>
    rw [add_zero, show 3 ^ k = 3 ^ k - 1 + 1 by omega, cnt_succ,
      show 3 ^ k - 1 + 1 - 1 = 3 ^ k - 1 by omega, show 3 ^ k - 1 + 1 = 3 ^ k by omega]
    simp [pow_mem_V, A, cnt_zero]
  | succ R ih =>
    rw [← add_assoc, cnt_succ, ih (by omega), A_succ]
    have hiff : 3 ^ k + R + 1 ∈ V ↔ low3 (R + 1) = 1 := by
      rw [mem_V_iff_low3_of_first_interval (k := k) (by omega) (by rw [pow_succ]; omega),
        add_assoc, low3_pow_add (by omega) (by omega)]
    by_cases h : low3 (R + 1) = 1
    · simp [h, hiff.2 h]; ring
    · simp [h, mt hiff.1 h]

/-- Proposition 3.1, second assertion: `[Q, 3Q/2)` contains exactly `(Q + 2k + 3)/4`
quotients. -/
theorem card_first_interval (k : ℕ) :
    4 * (cnt V (3 ^ k + rep k) - cnt V (3 ^ k - 1)) = 3 ^ k + 2 * k + 3 := by
  have h := two_mul_rep_add_one k
  rw [cnt_first_interval k (rep k) (by omega)]
  have hA := two_mul_A (rep k)
  rw [u_rep] at hA
  omega

/-! ## The lower bound -/

lemma cnt_V_pow_sub_one (k : ℕ) : 3 ^ k - 1 + 2 * k * (k + 2) ≤ 8 * cnt V (3 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := two_mul_rep_add_one k
    have h' := two_mul_rep_add_one (k + 1)
    have hrep : rep (k + 1) = 1 + 3 * rep k := rfl
    have hA := two_mul_A (rep k)
    rw [u_rep] at hA
    have h1 := cnt_first_interval k (rep k) (by omega)
    have e0 : 3 ^ k - 1 = 2 * rep k := by omega
    have e1 : 3 ^ (k + 1) - 1 = 2 * rep (k + 1) := by omega
    have h2 : cnt V (3 ^ k + rep k) ≤ cnt V (3 ^ (k + 1) - 1) :=
      cnt_mono _ (by rw [e1]; omega)
    rw [e0] at ih h1
    rw [e1] at h2 ⊢
    nlinarith

/-- **Theorem 1.1, lower bound:** `X/8 ≤ M_C(X)` for every real `X ≥ 1`. -/
theorem MC_lower (X : ℝ) (hX : 1 ≤ X) : X / 8 ≤ MC X := by
  set n := ⌊X⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hX
  have hXn : X < n + 1 := Nat.lt_floor_add_one X
  set k := Nat.log 3 n
  have hk1 : 3 ^ k ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hk2 : n < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlow := cnt_V_pow_sub_one k
  have h := two_mul_rep_add_one k
  have hsub : 3 ^ k - 1 + 1 = 3 ^ k := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  suffices hsuff : n + 1 ≤ 8 * cnt V n by
    rw [MC, ← hn]
    have : ((n + 1 : ℕ) : ℝ) ≤ ((8 * cnt V n : ℕ) : ℝ) := by exact_mod_cast hsuff
    push_cast at this
    linarith
  by_cases hcase : n ≤ 3 ^ k + rep k
  · obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le hk1
    have h1 := cnt_first_interval k R (by omega)
    have hA := two_mul_A R
    rw [← hR] at h1
    nlinarith
  · have h1 := cnt_first_interval k (rep k) (by omega)
    have h2 := cnt_mono V (show 3 ^ k + rep k ≤ n by omega)
    have hA := two_mul_A (rep k)
    rw [u_rep] at hA
    rw [pow_succ] at hk2
    nlinarith

/-! ## Proposition 3.2 and the upper bound -/

/-- The integers passing both elementary tests. -/
def Good : Set ℕ := {M | 0 < M ∧ low3 M = 1 ∧ M ∉ Oinf}

/-- The integers with `ℓ₃ = 1` lying in the gaps. -/
def Gap1 : Set ℕ := {M | low3 M = 1 ∧ M ∈ Oinf}

lemma cnt_union_of_disjoint {s t : Set ℕ} (h : Disjoint s t) (n : ℕ) :
    cnt (s ∪ t) n = cnt s n + cnt t n := by
  classical
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih =>
    rw [cnt_succ, cnt_succ, cnt_succ, ih]
    by_cases hs : n + 1 ∈ s
    · have ht : n + 1 ∉ t := fun ht => Set.disjoint_left.1 h hs ht
      simp [hs, ht]; ring
    · by_cases ht : n + 1 ∈ t <;> simp [hs, ht] <;> ring

lemma cnt_congr {s t : Set ℕ} (h : ∀ M, 0 < M → (M ∈ s ↔ M ∈ t)) (n : ℕ) : cnt s n = cnt t n := by
  have := cnt_sub_eq (m := 0) (n := n) (s := s) (t := t) (Nat.zero_le n)
    (fun x hx _ => h x hx)
  simp [cnt_zero] at this; exact this

lemma mem_V_or_F_iff {M : ℕ} (hM : 0 < M) : M ∈ V ∪ F ↔ M ∈ Good := by
  constructor
  · rintro (h | ⟨-, -, h3, h4⟩)
    · exact ⟨hM, low3_of_mem_V h, not_mem_Oinf_of_mem_V h⟩
    · refine ⟨hM, ?_, h4⟩
      rcases low3_pos hM with h | h; · exact h
      · exact absurd ⟨hM, h⟩ h3
  · rintro ⟨-, h1, h2⟩
    by_cases hV : M ∈ V
    · exact Or.inl hV
    · right; refine ⟨hM, hV, fun h => ?_, h2⟩
      rw [h.2] at h1; simp at h1

lemma cnt_V_add_cnt_F (n : ℕ) : cnt V n + cnt F n = cnt Good n := by
  rw [← cnt_union_of_disjoint]
  · exact cnt_congr (fun M hM => mem_V_or_F_iff hM) n
  · rw [Set.disjoint_left]; rintro M hV ⟨-, hV', -⟩; exact hV' hV

lemma cnt_L1_eq (n : ℕ) : A n = cnt Good n + cnt Gap1 n := by
  rw [A, ← cnt_union_of_disjoint]
  · refine cnt_congr (fun M hM => ?_) n
    simp only [L1, Good, Gap1, Set.mem_setOf_eq, Set.mem_union]
    tauto
  · rw [Set.disjoint_left]; rintro M ⟨-, -, h⟩ ⟨-, h'⟩; exact h h'

/-- The integers in `(2·3^k, (3^{k+2}-1)/2]` are not in a gap. -/
lemma not_mem_Oinf_between {k M : ℕ} (h1 : 2 * 3 ^ k < M) (h2 : M ≤ rep (k + 2)) : M ∉ Oinf := by
  rintro ⟨-, j, hj1, hj2⟩
  have hr := two_mul_rep_add_one (k + 2)
  rcases le_or_gt j k with hjk | hjk
  · have : 3 ^ j ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
    omega
  · have : 3 ^ (k + 2) ≤ 3 * 3 ^ j := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- The integers in `((3^{k+2}-1)/2, 2·3^{k+1}]` form the gap at scale `3^{k+1}`. -/
lemma mem_Oinf_between {k M : ℕ} (h1 : rep (k + 2) < M) (h2 : M ≤ 2 * 3 ^ (k + 1)) : M ∈ Oinf := by
  have hr := two_mul_rep_add_one (k + 2)
  have hr' : 2 * rep (k + 2) + 1 = 3 * 3 ^ (k + 1) := by rw [hr, ← pow_succ']
  exact ⟨by omega, k + 1, by omega, h2⟩

/-- The number `g_j` of candidates removed by the gap at scale `3^j`. -/
noncomputable def gapCount (j : ℕ) : ℕ := A (2 * 3 ^ j) - A (rep (j + 1))

lemma two_mul_add_one_le_pow (j : ℕ) : 2 * j + 1 ≤ 3 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

lemma four_mul_gapCount (j : ℕ) : 4 * gapCount j + 2 * j + 1 = 3 ^ j := by
  have h1 := two_mul_A (2 * 3 ^ j)
  have h2 := two_mul_A (rep (j + 1))
  rw [u_two_mul_pow] at h1
  rw [u_rep] at h2
  have h3 := two_mul_rep_add_one (j + 1)
  have h4 : 3 ^ (j + 1) = 3 * 3 ^ j := pow_succ' 3 j
  have h5 := two_mul_add_one_le_pow j
  unfold gapCount
  omega

lemma cnt_Gap1_two_mul_pow (k : ℕ) : cnt Gap1 (2 * 3 ^ k) = ∑ j ∈ range (k + 1), gapCount j := by
  classical
  induction k with
  | zero =>
    have : cnt Gap1 2 = 0 := by
      rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, cnt_succ, cnt_succ, cnt_zero]
      have h1 : (0 + 1 : ℕ) ∉ Gap1 := by
        rintro ⟨-, -, j, hj, -⟩; have := Nat.one_le_pow j 3 (by norm_num); omega
      have h2 : (0 + 1 + 1 : ℕ) ∉ Gap1 := by
        rintro ⟨h, -⟩; rw [low3_of_mod (by norm_num)] at h; norm_num at h
      simp [h1, h2]
    have hg : gapCount 0 = 0 := by have := four_mul_gapCount 0; simp at this; omega
    simp [this, hg]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    have hr := two_mul_rep_add_one (k + 2)
    have e2 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; ring
    have e1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have hle1 : 2 * 3 ^ k ≤ rep (k + 2) := by omega
    have hle2 : rep (k + 2) ≤ 2 * 3 ^ (k + 1) := by omega
    have c1 : cnt Gap1 (rep (k + 2)) = cnt Gap1 (2 * 3 ^ k) :=
      cnt_const hle1 (fun x h1 h2 hx => not_mem_Oinf_between h1 h2 hx.2)
    have c2 := cnt_sub_eq (s := Gap1) (t := L1) hle2 (fun x h1 h2 =>
      ⟨fun h => h.1, fun h => ⟨h, mem_Oinf_between h1 h2⟩⟩)
    have c3 := cnt_mono L1 hle2
    unfold gapCount
    rw [show k + 1 + 1 = k + 2 by ring]
    simp only [A] at *
    omega

lemma cnt_Gap1_const {k m : ℕ} (h1 : 2 * 3 ^ k ≤ m) (h2 : m ≤ rep (k + 2)) :
    cnt Gap1 m = ∑ j ∈ range (k + 1), gapCount j := by
  rw [← cnt_Gap1_two_mul_pow]
  exact cnt_const h1 (fun x hx1 hx2 hx => not_mem_Oinf_between hx1 (by omega) hx.2)

lemma sum_gapCount (k : ℕ) :
    8 * ∑ j ∈ range (k + 1), gapCount j + 2 * (k + 1) ^ 2 + 1 = 3 * 3 ^ k := by
  induction k with
  | zero => have := four_mul_gapCount 0; simp at this ⊢; omega
  | succ k ih =>
    rw [sum_range_succ]
    have h1 := four_mul_gapCount (k + 1)
    have h2 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    nlinarith

/-- **Proposition 3.2** (natural-number form). Let `Q = 3^k`, `2Q ≤ N < 6Q` and
`n = min(N, (9Q-1)/2)`. Then `8 (M_C(N) + S(N)) = 8 A(n) - 3Q + 1 + 2(k+1)²`. -/
theorem cnt_V_add_F_eq {k N : ℕ} (h1 : 2 * 3 ^ k ≤ N) (h2 : N < 6 * 3 ^ k) :
    8 * (cnt V N + cnt F N) + 3 * 3 ^ k = 8 * A (min N (rep (k + 2))) + 1 + 2 * (k + 1) ^ 2 := by
  set n := min N (rep (k + 2))
  have hr := two_mul_rep_add_one (k + 2)
  rw [pow_succ, pow_succ] at hr
  have hn1 : 2 * 3 ^ k ≤ n := le_min h1 (by omega)
  have hn2 : n ≤ rep (k + 2) := min_le_right _ _
  -- no good candidates in `(n, N]`
  have hgood : cnt Good N = cnt Good n := by
    refine cnt_const (min_le_left _ _) (fun x hx1 hx2 hx => ?_)
    have : rep (k + 2) < x := by
      rcases le_total N (rep (k + 2)) with h | h
      · have : n = N := min_eq_left h
        omega
      · have : n = rep (k + 2) := min_eq_right h
        omega
    exact hx.2.2 (mem_Oinf_between this (by rw [pow_succ]; omega))
  have hA := cnt_L1_eq n
  have hG := cnt_Gap1_const hn1 hn2
  have hS := sum_gapCount k
  rw [cnt_V_add_cnt_F, hgood]
  omega

/-- The envelope `G(t)` of Proposition 3.2. -/
noncomputable def envelope (t : ℝ) : ℝ := if t ≤ 9 / 2 then 1 / 2 - 3 / (8 * t) else 15 / (8 * t)

lemma envelope_le (t : ℝ) (ht : 2 ≤ t) : envelope t ≤ 5 / 12 := by
  unfold envelope
  split_ifs with h
  · rw [sub_le_iff_le_add, div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  · push_neg at h
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- Proposition 3.2, the real form `M_C(X) + S(X) = X G(t) + O(log²(2X))`, with an explicit
error: the difference is at most `(k+2)²` in absolute value, where `Q = 3^k`. -/
theorem MC_add_SF_envelope {X : ℝ} {k : ℕ} (h1 : 2 * (3 : ℝ) ^ k ≤ X) (h2 : X < 6 * (3 : ℝ) ^ k) :
    |((MC X + SF X : ℕ) : ℝ) - X * envelope (X / 3 ^ k)| ≤ ((k : ℝ) + 2) ^ 2 := by
  set N := ⌊X⌋₊ with hN
  have hQ : (0 : ℝ) < 3 ^ k := by positivity
  have hN1 : 2 * 3 ^ k ≤ N := by
    apply Nat.le_floor; push_cast; exact h1
  have hX0 : 0 ≤ X := by linarith
  have hN2 : N < 6 * 3 ^ k := by
    have : (N : ℝ) ≤ X := Nat.floor_le hX0
    exact_mod_cast (lt_of_le_of_lt this h2)
  have hXN : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hXN' : X < N + 1 := Nat.lt_floor_add_one X
  have key := cnt_V_add_F_eq hN1 hN2
  set n := min N (rep (k + 2)) with hn
  have hAn := two_mul_A n
  have hr := two_mul_rep_add_one (k + 2)
  have hun : u n ≤ k + 2 := u_lt (by
    have : n ≤ rep (k + 2) := min_le_right _ _
    omega)
  rw [MC, SF, ← hN]
  have keyR : (8 * ((cnt V N + cnt F N : ℕ) : ℝ)) + 3 * 3 ^ k =
      4 * ((n : ℝ) + u n) + 1 + 2 * ((k : ℝ) + 1) ^ 2 := by
    have : 8 * (cnt V N + cnt F N) + 3 * 3 ^ k = 4 * (n + u n) + 1 + 2 * (k + 1) ^ 2 := by omega
    exact_mod_cast this
  have hunR : (u n : ℝ) ≤ k + 2 := by exact_mod_cast hun
  have hu0 : (0 : ℝ) ≤ u n := by positivity
  set Q : ℝ := 3 ^ k
  have hk0 : (0 : ℝ) ≤ k := by positivity
  unfold envelope
  have hXQ : X / Q * Q = X := div_mul_cancel₀ X hQ.ne'
  split_ifs with ht
  · -- `n = N`
    have hle : (N : ℝ) * 2 ≤ 9 * Q := by
      have : X ≤ 9 / 2 * Q := by rwa [div_le_iff₀ hQ] at ht
      linarith
    have hnN : n = N := by
      apply min_eq_left
      have h9 : (N * 2 : ℕ) ≤ 9 * 3 ^ k := by
        have : ((N * 2 : ℕ) : ℝ) ≤ ((9 * 3 ^ k : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have e9 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_add]; ring
      omega
    rw [hnN] at keyR hunR hu0
    have hX' : X ≠ 0 := by linarith
    have : X * (1 / 2 - 3 / (8 * (X / Q))) = X / 2 - 3 * Q / 8 := by
      field_simp
    rw [this, abs_le]
    constructor <;> nlinarith
  · -- `n = (9Q-1)/2`
    push_neg at ht
    have hgt : 9 * Q < 2 * X := by rw [lt_div_iff₀ hQ] at ht; linarith
    have hnr : n = rep (k + 2) := by
      apply min_eq_right
      have h3 : (2 * rep (k + 2) + 1 : ℝ) = 3 ^ (k + 2) := by exact_mod_cast hr
      rw [pow_add] at h3; push_cast at h3
      have : (rep (k + 2) : ℝ) < N + 1 := by nlinarith
      have : rep (k + 2) < N + 1 := by exact_mod_cast this
      omega
    have h3 : (2 * rep (k + 2) + 1 : ℝ) = 3 ^ (k + 2) := by exact_mod_cast hr
    rw [pow_add] at h3; push_cast at h3
    rw [hnr] at keyR hunR hu0
    have hX' : X ≠ 0 := by linarith
    have : X * (15 / (8 * (X / Q))) = 15 * Q / 8 := by
      field_simp
    rw [this, abs_le]
    constructor <;> nlinarith

/-- **Theorem 1.1, upper bound** (explicit form): `M_C(X) ≤ 5X/12 + (log₃ X + 2)²`. -/
theorem MC_upper (X : ℝ) (hX : 1 ≤ X) : (MC X : ℝ) ≤ 5 / 12 * X + (Real.logb 3 X + 2) ^ 2 := by
  have hlog0 : 0 ≤ Real.logb 3 X := Real.logb_nonneg (by norm_num) hX
  by_cases hX2 : X < 2
  · have : MC X ≤ 1 := by
      rw [MC]
      have : ⌊X⌋₊ ≤ 1 := by
        have := Nat.floor_lt (by linarith : (0 : ℝ) ≤ X) |>.2 (show X < (2 : ℕ) by exact_mod_cast hX2)
        omega
      exact (cnt_le _ _).trans this
    have : (MC X : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith
  push_neg at hX2
  -- choose `k` with `2·3^k ≤ X < 6·3^k`
  set k := Nat.log 3 ⌊X / 2⌋₊ with hk
  have hfl : 1 ≤ ⌊X / 2⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
  have hk1 : 3 ^ k ≤ ⌊X / 2⌋₊ := Nat.pow_log_le_self 3 (by omega)
  have hk2 : ⌊X / 2⌋₊ < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hQ1 : 2 * (3 : ℝ) ^ k ≤ X := by
    have : ((3 ^ k : ℕ) : ℝ) ≤ X / 2 := (Nat.le_floor_iff (by positivity)).1 hk1
    push_cast at this; linarith
  have hQ2 : X < 6 * (3 : ℝ) ^ k := by
    have : X / 2 < ((3 ^ (k + 1) : ℕ) : ℝ) := (Nat.floor_lt (by positivity)).1 hk2
    push_cast at this; rw [pow_succ] at this; linarith
  have henv := MC_add_SF_envelope hQ1 hQ2
  have hG := envelope_le (X / 3 ^ k) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hkl : (k : ℝ) ≤ Real.logb 3 X := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]; linarith
  have hS : (0 : ℝ) ≤ SF X := by positivity
  rw [abs_le] at henv
  push_cast at henv
  have : X * envelope (X / 3 ^ k) ≤ X * (5 / 12) := mul_le_mul_of_nonneg_left hG (by linarith)
  have hk2' : ((k : ℝ) + 2) ^ 2 ≤ (Real.logb 3 X + 2) ^ 2 := by
    have : (0 : ℝ) ≤ k + 2 := by positivity
    nlinarith
  nlinarith

/-- **Theorem 1.1, upper bound** in the form `M_C(X) ≤ 5X/12 + O(log²(2X))`. -/
theorem MC_upper_bigO : ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (MC X : ℝ) ≤ 5 / 12 * X + C * Real.log (2 * X) ^ 2 := by
  refine ⟨(1 / Real.log 3 + 2 / Real.log 2) ^ 2, fun X hX => (MC_upper X hX).trans ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) (by linarith)
  have hLX : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hX0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have hb : Real.logb 3 X + 2 ≤ (1 / Real.log 3 + 2 / Real.log 2) * Real.log (2 * X) := by
    rw [Real.logb, add_mul, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
    have e1 : Real.log X / Real.log 3 ≤ Real.log (2 * X) / Real.log 3 :=
      div_le_div_of_nonneg_right hLX hl3.le
    have e2 : (2 : ℝ) ≤ 2 * Real.log (2 * X) / Real.log 2 := by
      rw [le_div_iff₀ hl2]; linarith
    linarith
  have h0 : 0 ≤ Real.logb 3 X + 2 := by
    have := Real.logb_nonneg (b := 3) (by norm_num) hX; linarith
  have := pow_le_pow_left₀ h0 hb 2
  rw [mul_pow] at this
  linarith

/-! ## Oscillation -/

/-- The ratio `f(X) = M_C(X)/X`. -/
noncomputable def ratio (X : ℝ) : ℝ := MC X / X

lemma MC_three_halves (k : ℕ) : MC (3 / 2 * 3 ^ k) = cnt V (3 ^ k + rep k) := by
  rw [MC]; congr 1
  have h := two_mul_rep_add_one k
  rw [Nat.floor_eq_iff (by positivity)]
  have : ((2 * rep k + 1 : ℕ) : ℝ) = 3 ^ k := by exact_mod_cast h
  push_cast at this ⊢
  constructor <;> nlinarith

lemma MC_two_mul (k : ℕ) : MC (2 * 3 ^ k) = cnt V (3 ^ k + rep k) := by
  rw [MC, show (2 : ℝ) * 3 ^ k = ((2 * 3 ^ k : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have h := two_mul_rep_add_one k
  exact cnt_const (by omega) (fun x h1 h2 hx =>
    not_mem_V_of_gap (k := k) (by omega) h2 hx)

lemma MC_pow (k : ℕ) : MC (3 ^ k) = cnt V (3 ^ k - 1) + 1 := by
  rw [MC, show (3 : ℝ) ^ k = ((3 ^ k : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have := cnt_first_interval k 0 (by have := Nat.one_le_pow k 3 (by norm_num); omega)
  simpa [A, cnt_zero] using this

/-- **Identity (3.3).** `f(3Q/2) - (f(Q) + 2 f(2Q))/3 = (Q + 2k - 1)/(12 Q)` for `Q = 3^k`. -/
theorem three_point_identity (k : ℕ) :
    ratio (3 / 2 * 3 ^ k) - (ratio (3 ^ k) + 2 * ratio (2 * 3 ^ k)) / 3 =
      ((3 : ℝ) ^ k + 2 * k - 1) / (12 * 3 ^ k) := by
  unfold ratio
  rw [MC_three_halves, MC_two_mul, MC_pow]
  have h1 := cnt_first_interval k (rep k) (by have := two_mul_rep_add_one k; omega)
  have hA := two_mul_A (rep k)
  rw [u_rep] at hA
  have h := two_mul_rep_add_one k
  have e : 4 * cnt V (3 ^ k + rep k) = 4 * (cnt V (3 ^ k - 1) + 1) + 3 ^ k + 2 * k - 1 := by
    omega
  have eR : (4 : ℝ) * cnt V (3 ^ k + rep k) = 4 * (cnt V (3 ^ k - 1) + 1) + 3 ^ k + 2 * k - 1 := by
    have h' : 4 * cnt V (3 ^ k + rep k) + 1 = 4 * (cnt V (3 ^ k - 1) + 1) + 3 ^ k + 2 * k := by
      omega
    have : ((4 * cnt V (3 ^ k + rep k) + 1 : ℕ) : ℝ) =
        ((4 * (cnt V (3 ^ k - 1) + 1) + 3 ^ k + 2 * k : ℕ) : ℝ) := by rw [h']
    push_cast at this; linarith
  have hQ : (0 : ℝ) < 3 ^ k := by positivity
  field_simp
  push_cast at eR ⊢
  linarith

lemma ratio_nonneg {X : ℝ} (hX : 0 ≤ X) : 0 ≤ ratio X := div_nonneg (Nat.cast_nonneg _) hX

lemma ratio_le_one {X : ℝ} (hX : 1 ≤ X) : ratio X ≤ 1 := by
  unfold ratio
  rw [div_le_one (by linarith)]
  have h1 : MC X ≤ ⌊X⌋₊ := cnt_le _ _
  have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have : (MC X : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h1
  linarith

lemma ratio_bdd_above : IsBoundedUnder (· ≤ ·) atTop ratio :=
  isBoundedUnder_of_eventually_le (a := 1) (eventually_atTop.2 ⟨1, fun X hX => ratio_le_one hX⟩)

lemma ratio_bdd_below : IsBoundedUnder (· ≥ ·) atTop ratio :=
  isBoundedUnder_of_eventually_ge (a := 0)
    (eventually_atTop.2 ⟨0, fun X hX => ratio_nonneg hX⟩)

/-- **Theorem 1.1, oscillation (1.2):** `limsup f - liminf f ≥ 1/12`. -/
theorem oscillation : 1 / 12 ≤ limsup ratio atTop - liminf ratio atTop := by
  by_contra hcon
  push_neg at hcon
  set a := limsup ratio atTop
  set b := liminf ratio atTop
  set ε := (1 / 12 - (a - b)) / 3 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hup : ∀ᶠ X in atTop, ratio X < a + ε :=
    eventually_lt_of_limsup_lt (by linarith) ratio_bdd_above
  have hdown : ∀ᶠ X in atTop, b - ε < ratio X :=
    eventually_lt_of_lt_liminf (by linarith) ratio_bdd_below
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hup.and hdown)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, X₀ ≤ (3 : ℝ) ^ k ∧ 1 ≤ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X₀ (by norm_num : (1 : ℝ) < 3)
    refine ⟨k + 1, ?_, by omega⟩
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
  have hQ : (0 : ℝ) < 3 ^ k := by positivity
  have h1 := hX₀ (3 / 2 * 3 ^ k) (by nlinarith [hk.1])
  have h2 := hX₀ (3 ^ k) hk.1
  have h3 := hX₀ (2 * 3 ^ k) (by nlinarith [hk.1])
  have hid := three_point_identity k
  have hge : 1 / 12 ≤ ((3 : ℝ) ^ k + 2 * k - 1) / (12 * 3 ^ k) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk.2
    nlinarith
  nlinarith [h1.1, h2.2, h3.2]

/-- Positive lower density: `liminf f ≥ 1/8`. -/
theorem liminf_ratio_ge : 1 / 8 ≤ liminf ratio atTop := by
  refine le_liminf_of_le ratio_bdd_above.isCoboundedUnder_ge ?_
  refine eventually_atTop.2 ⟨1, fun X hX => ?_⟩
  unfold ratio
  rw [le_div_iff₀ (by linarith)]
  have := MC_lower X hX
  linarith

/-- `𝒱` has no natural density. -/
theorem no_density : ¬ ∃ δ : ℝ, Tendsto ratio atTop (𝓝 δ) := by
  rintro ⟨δ, hδ⟩
  have h1 := hδ.limsup_eq
  have h2 := hδ.liminf_eq
  have := oscillation
  rw [h1, h2] at this
  norm_num at this

end TernaryQuotients
