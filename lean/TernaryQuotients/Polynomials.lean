/-
# Local and universal representations (Section 6): Theorems 6.1 and 6.3

A *finite representation* of `M` is a pair of nonzero polynomials `P, Q ∈ ℤ[t]` with
coefficients in `{0,1}` such that `P(3) = M Q(3)`. It is *universal* if `Q ∣ P` in `ℤ[t]`
and *local* otherwise (Anders–Dawsey–Reznick–Sisneros-Thiry, Definition 1.1).

For `M_{n,k} = 3^n + 3^k - 2`, `n > k ≥ 1`, we classify which types occur (Theorem 6.1) and
give the explicit witnesses of Theorem 6.3 for `N_k = 4·3^k - 2`.
-/
import TernaryQuotients.FirstInterval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.GeomSum

namespace TernaryQuotients

open Polynomial Finset

/-! ## Digit polynomials and representations -/

/-- A polynomial with all coefficients in `{0,1}`. -/
def IsDigitPoly (P : ℤ[X]) : Prop := ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

/-- A finite representation `P(3) = M Q(3)` of `M`. -/
def IsRep (M : ℕ) (P Q : ℤ[X]) : Prop :=
  IsDigitPoly P ∧ IsDigitPoly Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P.eval 3 = (M : ℤ) * Q.eval 3

/-- A universal representation: `Q ∣ P` in `ℤ[t]`. -/
def IsUniversal (M : ℕ) (P Q : ℤ[X]) : Prop := IsRep M P Q ∧ Q ∣ P

/-- A local representation: `Q ∤ P` in `ℤ[t]`. -/
def IsLocal (M : ℕ) (P Q : ℤ[X]) : Prop := IsRep M P Q ∧ ¬ Q ∣ P

lemma IsDigitPoly.coeff_nonneg {P : ℤ[X]} (h : IsDigitPoly P) (i : ℕ) : 0 ≤ P.coeff i := by
  rcases h i with h | h <;> rw [h] <;> norm_num

lemma IsDigitPoly.coeff_le_one {P : ℤ[X]} (h : IsDigitPoly P) (i : ℕ) : P.coeff i ≤ 1 := by
  rcases h i with h | h <;> rw [h] <;> norm_num

lemma IsDigitPoly.leadingCoeff {P : ℤ[X]} (h : IsDigitPoly P) (h0 : P ≠ 0) : P.leadingCoeff = 1 := by
  rcases h P.natDegree with h1 | h1
  · exact absurd (leadingCoeff_eq_zero.1 h1) h0
  · exact h1

lemma IsDigitPoly.monic {P : ℤ[X]} (h : IsDigitPoly P) (h0 : P ≠ 0) : P.Monic := h.leadingCoeff h0

/-- `2 Σ_{i<n} c_i 3^i + 1 ≤ 3^n` for digits `c_i ∈ {0,1}`. -/
lemma two_mul_sum_digits_le (n : ℕ) (c : ℕ → ℤ) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) :
    2 * ∑ i ∈ range n, c i * 3 ^ i + 1 ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := h1 n
    have : (0 : ℤ) < 3 ^ n := by positivity
    nlinarith

/-- A nonzero digit polynomial of degree `d` satisfies `3^d ≤ P(3) < 3^{d+1}/2`. -/
lemma eval_three_bounds {P : ℤ[X]} (h : IsDigitPoly P) (h0 : P ≠ 0) :
    (3 : ℤ) ^ P.natDegree ≤ P.eval 3 ∧ 2 * P.eval 3 < 3 ^ (P.natDegree + 1) := by
  rw [eval_eq_sum_range]
  constructor
  · have := single_le_sum (f := fun i => P.coeff i * (3 : ℤ) ^ i)
      (fun i _ => mul_nonneg (h.coeff_nonneg i) (by positivity))
      (mem_range.2 (Nat.lt_succ_self P.natDegree))
    rwa [show P.coeff P.natDegree = 1 from h.leadingCoeff h0, one_mul] at this
  · have := two_mul_sum_digits_le (P.natDegree + 1) P.coeff h.coeff_nonneg h.coeff_le_one
    linarith

lemma IsDigitPoly.eval_pos {P : ℤ[X]} (h : IsDigitPoly P) (h0 : P ≠ 0) : 0 < P.eval 3 :=
  lt_of_lt_of_le (by positivity) (eval_three_bounds h h0).1

/-! ## The first-nonzero-coefficient argument -/

/-- If `F(3) = 0` and every coefficient of degree `< n` lies in `[-2, 2]`, then `t^n ∣ F`. -/
lemma X_pow_dvd_of_eval_three {F : ℤ[X]} (hF : F.eval 3 = 0) {n : ℕ}
    (hc : ∀ i < n, -2 ≤ F.coeff i ∧ F.coeff i ≤ 2) : X ^ n ∣ F := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨G, rfl⟩ := ih (fun i hi => hc i (by omega))
    have hG : G.eval 3 = 0 := by
      simp only [eval_mul, eval_pow, eval_X] at hF
      exact (mul_eq_zero.1 hF).resolve_left (by positivity)
    have hc0 : G.coeff 0 = 0 := by
      have e := congrArg (eval 3) (divX_mul_X_add G)
      simp only [eval_add, eval_mul, eval_X, eval_C, hG] at e
      have h3 : (3 : ℤ) ∣ G.coeff 0 := ⟨-(G.divX.eval 3), by linarith⟩
      have := hc n (by omega)
      rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
      omega
    rw [pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 hc0)

/-- `G = 1 - t + t^k + t^n`. -/
noncomputable def Gpoly (n k : ℕ) : ℤ[X] := 1 - X + X ^ k + X ^ n

/-- `M_{n,k} = 3^n + 3^k - 2`. -/
def Mnk (n k : ℕ) : ℕ := 3 ^ n + 3 ^ k - 2

lemma Mnk_cast {n k : ℕ} (hk : 1 ≤ k) : ((Mnk n k : ℕ) : ℤ) = 3 ^ n + 3 ^ k - 2 := by
  have h3 : (3 : ℕ) ≤ 3 ^ k := by
    calc (3 : ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : (2 : ℕ) ≤ 3 ^ n + 3 ^ k := by have := Nat.zero_le (3 ^ n); linarith
  rw [show Mnk n k = 3 ^ n + 3 ^ k - 2 from rfl, Nat.cast_sub h2]; push_cast; ring

lemma eval_Gpoly (n k : ℕ) : (Gpoly n k).eval 3 = 3 ^ n + 3 ^ k - 2 := by
  simp [Gpoly]; ring

lemma coeff_X_pow_mul_ite (Q : ℤ[X]) (j i : ℕ) :
    (X ^ j * Q).coeff i = if j ≤ i then Q.coeff (i - j) else 0 := coeff_X_pow_mul' Q j i

lemma coeff_Gpoly_mul (n k : ℕ) (Q : ℤ[X]) (i : ℕ) :
    (Gpoly n k * Q).coeff i = Q.coeff i - (if 1 ≤ i then Q.coeff (i - 1) else 0) +
      (if k ≤ i then Q.coeff (i - k) else 0) + (if n ≤ i then Q.coeff (i - n) else 0) := by
  have : Gpoly n k * Q = Q - X ^ 1 * Q + X ^ k * Q + X ^ n * Q := by unfold Gpoly; ring
  rw [this, coeff_add, coeff_add, coeff_sub, coeff_X_pow_mul_ite, coeff_X_pow_mul_ite,
    coeff_X_pow_mul_ite]

/-- **Lemma 6.2, first assertion.** If `P(3) = M_{n,k} Q(3)` with digit polynomials, then
`t^n ∣ P - G Q`. -/
theorem X_pow_dvd_sub {n k : ℕ} (hk : 1 ≤ k) {P Q : ℤ[X]} (hP : IsDigitPoly P) (hQ : IsDigitPoly Q)
    (h : P.eval 3 = (Mnk n k : ℤ) * Q.eval 3) : X ^ n ∣ P - Gpoly n k * Q := by
  apply X_pow_dvd_of_eval_three
  · rw [eval_sub, eval_mul, eval_Gpoly, h, Mnk_cast hk]; ring
  · intro i hi
    rw [coeff_sub, coeff_Gpoly_mul, if_neg (by omega : ¬ n ≤ i)]
    have := hP.coeff_nonneg i; have := hP.coeff_le_one i
    have := hQ.coeff_nonneg i; have := hQ.coeff_le_one i
    have := hQ.coeff_nonneg (i - 1); have := hQ.coeff_le_one (i - 1)
    have := hQ.coeff_nonneg (i - k); have := hQ.coeff_le_one (i - k)
    split_ifs <;> constructor <;> linarith

/-! ## Normalization: removing the common power of `t` -/

lemma exists_X_pow_mul {Q : ℤ[X]} (hQ : IsDigitPoly Q) (h0 : Q ≠ 0) :
    ∃ v Q₁, Q = X ^ v * Q₁ ∧ IsDigitPoly Q₁ ∧ Q₁.coeff 0 = 1 := by
  set v := Q.natTrailingDegree
  obtain ⟨Q₁, hQ₁⟩ : X ^ v ∣ Q := X_pow_dvd_iff.2 (fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
  have hc : ∀ i, Q₁.coeff i = Q.coeff (i + v) := fun i => by
    rw [hQ₁, coeff_X_pow_mul]
  refine ⟨v, Q₁, hQ₁, fun i => hc i ▸ hQ (i + v), ?_⟩
  rw [hc, zero_add]
  rcases hQ v with h | h
  · exact absurd (trailingCoeff_eq_zero.1 h) h0
  · exact h

/-- Cancelling a factor with constant term `1`: `t^n ∣ F Q₁`, `Q₁(0) = 1` gives `t^n ∣ F`. -/
lemma X_pow_dvd_of_mul {F Q₁ : ℤ[X]} (hQ₁ : Q₁.coeff 0 = 1) {n : ℕ} (h : X ^ n ∣ F * Q₁) :
    X ^ n ∣ F := by
  by_cases hF : F = 0
  · simp [hF]
  have hQ0 : Q₁ ≠ 0 := fun h => by simp [h] at hQ₁
  have ht : Q₁.natTrailingDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact natTrailingDegree_le_of_ne_zero (by rw [hQ₁]; norm_num)
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  by_contra hne
  have h1 : F.natTrailingDegree ≤ d := natTrailingDegree_le_of_ne_zero hne
  have h2 : (F * Q₁).natTrailingDegree = F.natTrailingDegree := by
    rw [natTrailingDegree_mul hF hQ0, ht, add_zero]
  have h3 := h (F * Q₁).natTrailingDegree (by omega)
  have : (F * Q₁).trailingCoeff = 0 := h3
  rw [trailingCoeff_eq_zero] at this
  exact mul_ne_zero hF hQ0 this

/-- The degree count: for a representation of `M` with `3^n ≤ M < 3^{n+1}/2` one has
`deg P = deg Q + n` (by (1.2), since the ranges for distinct exponents are disjoint). -/
lemma natDegree_rep {M n : ℕ} (h1 : 3 ^ n ≤ M) (h2 : 2 * M < 3 ^ (n + 1)) {P Q : ℤ[X]}
    (hr : IsRep M P Q) : P.natDegree = Q.natDegree + n := by
  obtain ⟨hP, hQ, hP0, hQ0, he⟩ := hr
  obtain ⟨a1, a2⟩ := eval_three_bounds hP hP0
  obtain ⟨b1, b2⟩ := eval_three_bounds hQ hQ0
  have h1' : (3 : ℤ) ^ n ≤ M := by exact_mod_cast h1
  have h2' : 2 * (M : ℤ) < 3 ^ (n + 1) := by exact_mod_cast h2
  have hQpos : (0 : ℤ) < Q.eval 3 := hQ.eval_pos hQ0
  have hMQ : (0 : ℤ) ≤ (M : ℤ) * Q.eval 3 := mul_nonneg (by positivity) hQpos.le
  rcases lt_trichotomy P.natDegree (Q.natDegree + n) with h | h | h
  · exfalso
    have h3 : (3 : ℤ) ^ (P.natDegree + 1) ≤ 3 ^ (Q.natDegree + n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add (3 : ℤ) Q.natDegree n] at h3
    have h4 : (3 : ℤ) ^ Q.natDegree * 3 ^ n ≤ Q.eval 3 * M :=
      mul_le_mul b1 h1' (by positivity) hQpos.le
    rw [he] at a2
    have : 2 * ((M : ℤ) * Q.eval 3) < (M : ℤ) * Q.eval 3 :=
      calc 2 * ((M : ℤ) * Q.eval 3) < 3 ^ (P.natDegree + 1) := a2
        _ ≤ 3 ^ Q.natDegree * 3 ^ n := h3
        _ ≤ Q.eval 3 * M := h4
        _ = (M : ℤ) * Q.eval 3 := mul_comm _ _
    linarith
  · exact h
  · exfalso
    have h3 : (3 : ℤ) ^ (Q.natDegree + n + 2) ≤ 3 ^ (P.natDegree + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show Q.natDegree + n + 2 = (Q.natDegree + 1) + (n + 1) by ring,
      pow_add (3 : ℤ) (Q.natDegree + 1) (n + 1)] at h3
    have h4 : 2 * Q.eval 3 * (2 * M) < 3 ^ (Q.natDegree + 1) * 3 ^ (n + 1) :=
      mul_lt_mul'' b2 h2' (by positivity) (by positivity)
    have h5 : (3 : ℤ) ^ (P.natDegree + 1) = 3 * 3 ^ P.natDegree := by ring
    rw [he] at a1
    have : 4 * ((M : ℤ) * Q.eval 3) < 3 * ((M : ℤ) * Q.eval 3) :=
      calc 4 * ((M : ℤ) * Q.eval 3) = 2 * Q.eval 3 * (2 * M) := by ring
        _ < 3 ^ (Q.natDegree + 1) * 3 ^ (n + 1) := h4
        _ ≤ 3 ^ (P.natDegree + 1) := h3
        _ = 3 * 3 ^ P.natDegree := h5
        _ ≤ 3 * ((M : ℤ) * Q.eval 3) := by linarith
    linarith

lemma Gpoly_monic {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (Gpoly n k).Monic ∧ (Gpoly n k).natDegree = n := by
  have hnat : (1 - X + X ^ k : ℤ[X]).natDegree ≤ k :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (by simp) (natDegree_X_le.trans hk))) (natDegree_X_pow_le k))
  have hlow : (1 - X + X ^ k : ℤ[X]).degree < (X ^ n : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (lt_of_le_of_lt hnat hkn))
  have e : Gpoly n k = X ^ n + (1 - X + X ^ k) := by unfold Gpoly; ring
  rw [e]
  refine ⟨(monic_X_pow n).add_of_left hlow, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hlow, natDegree_X_pow]

/-- **Lemma 6.2, second assertion.** In every universal representation of `M_{n,k}` the
quotient is `G`, i.e. `P = G Q`. -/
theorem universal_eq_G {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {P Q : ℤ[X]}
    (hu : IsUniversal (Mnk n k) P Q) : P = Gpoly n k * Q := by
  obtain ⟨⟨hP, hQ, hP0, hQ0, he⟩, H, rfl⟩ := hu
  obtain ⟨v, Q₁, rfl, hQ₁, hQ₁0⟩ := exists_X_pow_mul hQ hQ0
  have hQ₁0' : Q₁ ≠ 0 := fun h => by simp [h] at hQ₁0
  have hH0 : H ≠ 0 := fun h => by simp [h] at hP0
  -- the normalized representation `H Q₁ / Q₁`
  have hP₁ : IsDigitPoly (H * Q₁) := fun i => by
    have := hP (i + v)
    rwa [show X ^ v * Q₁ * H = X ^ v * (H * Q₁) by ring, coeff_X_pow_mul] at this
  have heval : (H * Q₁).eval 3 = (Mnk n k : ℤ) * Q₁.eval 3 := by
    simp only [eval_mul, eval_pow, eval_X] at he ⊢
    have : (3 : ℤ) ^ v ≠ 0 := by positivity
    apply mul_left_cancel₀ this
    linear_combination he
  have hdvd := X_pow_dvd_sub hk hP₁ hQ₁ heval
  rw [show H * Q₁ - Gpoly n k * Q₁ = (H - Gpoly n k) * Q₁ by ring] at hdvd
  have hdvd' := X_pow_dvd_of_mul hQ₁0 hdvd
  -- degrees and leading coefficients
  have hMnk : Mnk n k = 3 ^ n + 3 ^ k - 2 := rfl
  have h3k : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h3n : 3 ^ k * 3 ≤ 3 ^ n := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hkn
  have hrange1 : 3 ^ n ≤ Mnk n k := by rw [hMnk]; omega
  have hrange2 : 2 * Mnk n k < 3 ^ (n + 1) := by rw [hMnk, pow_succ]; omega
  have hdeg := natDegree_rep hrange1 hrange2 ⟨hP₁, hQ₁, mul_ne_zero hH0 hQ₁0', hQ₁0', heval⟩
  rw [natDegree_mul hH0 hQ₁0'] at hdeg
  have hHdeg : H.natDegree = n := by omega
  have hHlead : H.leadingCoeff = 1 := by
    have := hP₁.leadingCoeff (mul_ne_zero hH0 hQ₁0')
    rw [leadingCoeff_mul, hQ₁.leadingCoeff hQ₁0', mul_one] at this
    exact this
  obtain ⟨hGm, hGdeg⟩ := Gpoly_monic hk hkn
  have hHG : H = Gpoly n k := by
    by_contra hne
    have hsub : H - Gpoly n k ≠ 0 := sub_ne_zero.2 hne
    have hlt : (H - Gpoly n k).degree < (H).degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree hH0, degree_eq_natDegree hGm.ne_zero, hHdeg, hGdeg]
      · exact hH0
      · rw [hHlead, hGm.leadingCoeff]
    have hlt' : (H - Gpoly n k).degree < (X ^ n : ℤ[X]).degree :=
      calc (H - Gpoly n k).degree < H.degree := hlt
        _ = (X ^ n : ℤ[X]).degree := by rw [degree_X_pow, degree_eq_natDegree hH0, hHdeg]
    exact hsub (eq_zero_of_dvd_of_degree_lt hdvd' hlt')
  rw [hHG]; ring

/-! ## Polynomials with prescribed exponents -/

/-- `Σ_{i ∈ s} t^i`. -/
noncomputable def ofExps (s : Finset ℕ) : ℤ[X] := ∑ i ∈ s, X ^ i

lemma coeff_ofExps (s : Finset ℕ) (j : ℕ) : (ofExps s).coeff j = if j ∈ s then 1 else 0 := by
  simp [ofExps, finsetSum_coeff, coeff_X_pow]

lemma ofExps_isDigit (s : Finset ℕ) : IsDigitPoly (ofExps s) := fun i => by
  rw [coeff_ofExps]; split_ifs <;> simp

lemma ofExps_ne_zero {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) : ofExps s ≠ 0 := fun h => by
  have := coeff_ofExps s j
  rw [h, if_pos hj] at this; simp at this

lemma ofExps_union {s t : Finset ℕ} (h : Disjoint s t) : ofExps (s ∪ t) = ofExps s + ofExps t :=
  sum_union h

lemma ofExps_singleton (a : ℕ) : ofExps {a} = X ^ a := by simp [ofExps]

/-- The geometric sum `S_L = 1 + t + ⋯ + t^{L-1}`. -/
noncomputable def Sg (L : ℕ) : ℤ[X] := ∑ i ∈ range L, X ^ i

lemma ofExps_range (L : ℕ) : ofExps (range L) = Sg L := rfl

lemma ofExps_Ico (a L : ℕ) : ofExps (Ico a (a + L)) = X ^ a * Sg L := by
  rw [ofExps, sum_Ico_eq_sum_range, Sg, mul_sum]
  simp [pow_add]

lemma Sg_succ (L : ℕ) : Sg (L + 1) = Sg L + X ^ L := sum_range_succ _ _

lemma Sg_mul (L : ℕ) : Sg L * (X - 1) = X ^ L - 1 := geom_sum_mul X L

lemma eval_ofExps_pos {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) : 0 < (ofExps s).eval 3 :=
  (ofExps_isDigit s).eval_pos (ofExps_ne_zero hj)

lemma natDegree_ofExps {s : Finset ℕ} {d : ℕ} (hd : d ∈ s) (hmax : ∀ i ∈ s, i ≤ d) :
    (ofExps s).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_ofExps, if_neg (fun h => by have := hmax N h; omega)]
  · rw [coeff_ofExps, if_pos hd]; norm_num

/-! ## Digit polynomials of natural numbers -/

/-- The digit polynomial `Σ_{i<L} d_i t^i` of a natural number, `L = n + 1`. -/
noncomputable def polyOf (n : ℕ) : ℤ[X] := ∑ i ∈ range (n + 1), C (tdig n i : ℤ) * X ^ i

lemma sum_tdig {n L : ℕ} (h : n < 3 ^ L) : ∑ i ∈ range L, tdig n i * 3 ^ i = n := by
  induction L generalizing n with
  | zero => simp at h; simp [h]
  | succ L ih =>
    rw [sum_range_succ', tdig_zero]
    simp only [tdig_succ, pow_succ, ← mul_assoc]
    rw [← sum_mul, ih (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h)]
    simp; omega

lemma polyOf_isDigit {n : ℕ} (h : n ∈ D) : IsDigitPoly (polyOf n) := fun i => by
  simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single i (fun b _ hb => if_neg (Ne.symm hb)) (fun hi => by
    have : n < 3 ^ i := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (by simp at hi; omega))
    simp [tdig, Nat.div_eq_of_lt this])]
  split_ifs
  · have := h i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
  · simp

lemma eval_polyOf (n : ℕ) : (polyOf n).eval 3 = n := by
  simp only [polyOf, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have := sum_tdig (n := n) (L := n + 1) (Nat.lt_pow_self (by norm_num) |>.trans
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
  exact_mod_cast this

lemma polyOf_ne_zero {n : ℕ} (h : 0 < n) : polyOf n ≠ 0 := fun h0 => by
  have := eval_polyOf n; rw [h0] at this; simp at this; omega

/-- Every quotient `M ∈ 𝒱` has a finite representation. -/
lemma exists_rep_of_mem_V {M : ℕ} (h : M ∈ V) : ∃ P Q, IsRep M P Q := by
  obtain ⟨hM, N, hN, hND, hMN⟩ := h
  refine ⟨polyOf (M * N), polyOf N, polyOf_isDigit hMN, polyOf_isDigit hND,
    polyOf_ne_zero (Nat.mul_pos hM hN), polyOf_ne_zero hN, ?_⟩
  rw [eval_polyOf, eval_polyOf]; push_cast; ring

/-! ## Theorem 6.1 -/

lemma Mnk_mod {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Mnk n k % 3 = 1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_lt hkn
  unfold Mnk
  rw [show k' + 1 + n' + 1 = (k' + n' + 1) + 1 by ring, pow_succ, pow_succ]
  have : 1 ≤ 3 ^ k' := Nat.one_le_pow _ _ (by norm_num)
  omega

lemma Mnk_mem_V {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Mnk n k ∈ V := by
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h4 : 3 ^ k * 3 ≤ 3 ^ n := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hkn
  rw [mem_V_iff_low3_of_first_interval (k := n) (by unfold Mnk; omega)
    (by unfold Mnk; rw [pow_succ]; omega)]
  rw [low3_of_mod (by rw [Mnk_mod hk hkn]; norm_num), Mnk_mod hk hkn]

/-- **Theorem 6.1, `k = 1`:** a universal representation exists and none is local. -/
theorem types_k_one {n : ℕ} (hn : 1 < n) :
    (∃ P Q, IsUniversal (Mnk n 1) P Q) ∧ ¬ ∃ P Q, IsLocal (Mnk n 1) P Q := by
  constructor
  · refine ⟨1 + X ^ n, 1, ⟨⟨?_, ?_, ?_, one_ne_zero, ?_⟩, one_dvd _⟩⟩
    · intro i
      simp only [coeff_add, coeff_one, coeff_X_pow]
      by_cases h0 : i = 0 <;> by_cases hn' : i = n <;> simp [h0, hn'] <;> omega
    · intro i; simp only [coeff_one]; split_ifs <;> simp
    · intro h
      have := congrArg (fun p => p.coeff 0) h
      rw [coeff_add, coeff_one, coeff_X_pow, if_pos rfl, if_neg (by omega), coeff_zero] at this
      norm_num at this
    · rw [Mnk_cast le_rfl]; simp; ring
  · rintro ⟨P, Q, ⟨hP, hQ, hP0, hQ0, he⟩, hnd⟩
    apply hnd
    -- every coefficient of `P - G Q` lies in `[-2, 1]`
    have hG : Gpoly n 1 = 1 + X ^ n := by unfold Gpoly; ring
    have hdvd : ∀ N, X ^ N ∣ P - Gpoly n 1 * Q := fun N => by
      apply X_pow_dvd_of_eval_three
      · rw [eval_sub, eval_mul, eval_Gpoly, he, Mnk_cast le_rfl]; ring
      · intro i _
        rw [hG, coeff_sub, show (1 + X ^ n) * Q = Q + X ^ n * Q by ring, coeff_add,
          coeff_X_pow_mul_ite]
        have := hP.coeff_nonneg i; have := hP.coeff_le_one i
        have := hQ.coeff_nonneg i; have := hQ.coeff_le_one i
        have := hQ.coeff_nonneg (i - n); have := hQ.coeff_le_one (i - n)
        split_ifs <;> constructor <;> linarith
    have h0 : P - Gpoly n 1 * Q = 0 := by
      by_contra hne
      have := hdvd ((P - Gpoly n 1 * Q).natDegree + 1)
      have := natDegree_le_of_dvd this hne
      rw [natDegree_X_pow] at this; omega
    exact ⟨Gpoly n 1, by rw [sub_eq_zero] at h0; rw [h0]; ring⟩

/-- **Theorem 6.1, `k ≥ 2`, `k < n < 2k`:** no universal representation exists, but a local one
does. -/
theorem types_middle {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hn : n < 2 * k) :
    (¬ ∃ P Q, IsUniversal (Mnk n k) P Q) ∧ ∃ P Q, IsLocal (Mnk n k) P Q := by
  have noUniv : ¬ ∃ P Q, IsUniversal (Mnk n k) P Q := by
    rintro ⟨P, Q, hu⟩
    have hPG := universal_eq_G (by omega) hkn hu
    obtain ⟨⟨hP, hQ, hP0, hQ0, -⟩, -⟩ := hu
    -- normalize: `Q = t^v Q₁`, `P₁ = G Q₁`
    obtain ⟨v, Q₁, rfl, hQ₁, hq0⟩ := exists_X_pow_mul hQ hQ0
    have hP₁ : IsDigitPoly (Gpoly n k * Q₁) := fun i => by
      have := hP (i + v)
      rwa [hPG, show Gpoly n k * (X ^ v * Q₁) = X ^ v * (Gpoly n k * Q₁) by ring,
        coeff_X_pow_mul] at this
    set q := Q₁.coeff
    have hq01 : ∀ i, q i = 0 ∨ q i = 1 := hQ₁
    have hpc := fun i => coeff_Gpoly_mul n k Q₁ i
    have hp01 : ∀ i, 0 ≤ (Gpoly n k * Q₁).coeff i ∧ (Gpoly n k * Q₁).coeff i ≤ 1 :=
      fun i => ⟨hP₁.coeff_nonneg i, hP₁.coeff_le_one i⟩
    -- (1) `q_i = 1` for `i < k`
    have s1 : ∀ i < k, q i = 1 := by
      intro i hi
      induction i with
      | zero => exact hq0
      | succ i ih =>
        have h1 := (hp01 (i + 1)).1
        rw [hpc, if_pos (by omega), if_neg (by omega), if_neg (by omega)] at h1
        simp only [Nat.add_sub_cancel, add_zero] at h1
        have h2 := ih (by omega)
        have h3 := hQ₁.coeff_le_one (i + 1)
        exact le_antisymm h3 (by linarith)
    -- (2) `q_{i} ≤ q_{i-1}` for `k ≤ i < n`
    have s2 : ∀ i, k ≤ i → i < n → q i ≤ q (i - 1) := by
      intro i h1 h2
      have := (hp01 i).2
      rw [hpc, if_pos (by omega), if_pos h1, if_neg (by omega), s1 (i - k) (by omega)] at this
      linarith
    -- (3) at `i = n`
    have s3 : q n = 0 ∧ q (n - 1) = 1 := by
      have := (hp01 n).2
      rw [hpc, if_pos (by omega), if_pos (by omega), if_pos le_rfl, s1 (n - k) (by omega),
        Nat.sub_self, hq0] at this
      rcases hq01 n with h | h <;> rcases hq01 (n - 1) with h' | h' <;> rw [h, h'] at this <;>
        first | exact ⟨h, h'⟩ | (exfalso; linarith)
    -- (4) all `q_i = 1` for `i < n`
    have s4 : ∀ i < n, q i = 1 := by
      intro i hi
      by_cases hik : i < k
      · exact s1 i hik
      · -- downward induction from `n - 1`
        have : ∀ t, t ≤ n - 1 - i → q (n - 1 - t) = 1 := by
          intro t ht
          induction t with
          | zero => simpa using s3.2
          | succ t ih =>
            have := s2 (n - 1 - t) (by omega) (by omega)
            rw [ih (by omega), show n - 1 - t - 1 = n - 1 - (t + 1) by omega] at this
            rcases hq01 (n - 1 - (t + 1)) with h | h; · rw [h] at this; linarith
            · exact h
        have := this (n - 1 - i) le_rfl
        rwa [show n - 1 - (n - 1 - i) = i by omega] at this
    -- (5) the coefficient at `n + 1` is at least `2`
    have := (hp01 (n + 1)).2
    rw [hpc, if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show n + 1 - 1 = n by omega, s3.1, s4 (n + 1 - k) (by omega),
      show n + 1 - n = 1 by omega, s4 1 (by omega)] at this
    have := hQ₁.coeff_nonneg (n + 1)
    linarith
  refine ⟨noUniv, ?_⟩
  obtain ⟨P, Q, hr⟩ := exists_rep_of_mem_V (Mnk_mem_V (by omega) hkn)
  exact ⟨P, Q, hr, fun hd => noUniv ⟨P, Q, hr, hd⟩⟩

/-- Formula (6.2): `G S_k = 1 + B_{k+1,2k-1} + B_{n,n+k-1}`. -/
lemma universal_identity {n k : ℕ} (hk : 2 ≤ k) :
    Gpoly n k * Sg k = 1 + X ^ (k + 1) * Sg (k - 1) + X ^ n * Sg k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  simp only [Nat.add_sub_cancel]
  have h1 := Sg_mul k'
  rw [Sg_succ]
  unfold Gpoly
  linear_combination (-X ^ (k' + 1) - 1 : ℤ[X]) * h1

/-- From `G Q = P + (3 - t) W` with `W ≠ 0`, a local representation. -/
lemma local_of_identity {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {P Q W : ℤ[X]} (hP : IsDigitPoly P)
    (hQ : IsDigitPoly Q) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hW : W ≠ 0)
    (h : Gpoly n k * Q = P + (3 - X) * W) : IsLocal (Mnk n k) P Q := by
  have hr : IsRep (Mnk n k) P Q := by
    refine ⟨hP, hQ, hP0, hQ0, ?_⟩
    have := congrArg (eval 3) h
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_ofNat] at this
    rw [eval_Gpoly] at this
    rw [Mnk_cast hk]; linarith
  refine ⟨hr, fun hd => hW ?_⟩
  have := universal_eq_G hk hkn ⟨hr, hd⟩
  rw [this] at h
  have h3 : (3 - X : ℤ[X]) ≠ 0 := fun h => by
    have := congrArg (fun p => p.coeff 1) h; simp at this
  exact (mul_eq_zero.1 (by linear_combination -h)).resolve_left h3

/-- **Theorem 6.1, `k ≥ 2`, `n ≥ 2k`:** both universal and local representations exist. -/
theorem types_large {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (∃ P Q, IsUniversal (Mnk n k) P Q) ∧ ∃ P Q, IsLocal (Mnk n k) P Q := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  constructor
  · -- `Q = S_k`, `P = 1 + B_{k+1,2k-1} + B_{n,n+k-1}`
    set s : Finset ℕ := {0} ∪ Ico (k' + 3) (k' + 3 + (k' + 1)) ∪ Ico n (n + (k' + 2))
    have d1 : Disjoint ({0} : Finset ℕ) (Ico (k' + 3) (k' + 3 + (k' + 1))) := by
      rw [disjoint_left]; intro x hx hy; simp at hx hy; omega
    have d2 : Disjoint ({0} ∪ Ico (k' + 3) (k' + 3 + (k' + 1))) (Ico n (n + (k' + 2))) := by
      rw [disjoint_left]; intro x hx hy; simp at hx hy; omega
    have hPs : ofExps s = Gpoly n (k' + 2) * Sg (k' + 2) := by
      rw [ofExps_union d2, ofExps_union d1, ofExps_singleton, ofExps_Ico, ofExps_Ico,
        universal_identity (by omega)]
      (simp only [show k' + 2 - 1 = k' + 1 by omega, pow_zero]) <;> ring
    refine ⟨ofExps s, Sg (k' + 2), ⟨⟨ofExps_isDigit s, ofExps_isDigit _, ofExps_ne_zero
      (j := 0) (by simp [s]), ofExps_ne_zero (j := 0) (by simp), ?_⟩, ⟨Gpoly n (k' + 2), ?_⟩⟩⟩
    · have := congrArg (eval 3) hPs
      rw [eval_mul, eval_Gpoly] at this
      rw [this, Mnk_cast (by omega)]
    · rw [hPs]; ring
  · rcases hn.lt_or_eq with hn' | rfl
    · -- `n > 2k`: write `n = 2k + 1 + e`
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hn'
      set Qs : Finset ℕ := range (k' + 2) ∪ {2 * k' + 4 + e} ∪ {3 * k' + 6 + e}
      set Ps : Finset ℕ := {0} ∪ Ico (k' + 3) (k' + 3 + (k' + 1)) ∪ {2 * k' + 4 + e} ∪
        Ico (2 * k' + 6 + e) (2 * k' + 6 + e + k') ∪ {4 * k' + 8 + e} ∪ {4 * k' + 9 + 2 * e} ∪
        {5 * k' + 11 + 2 * e}
      have hQv : ofExps Qs = Sg (k' + 2) + X ^ (2 * k' + 4 + e) + X ^ (3 * k' + 6 + e) := by
        rw [ofExps_union (by rw [disjoint_left]; intro x hx hy; simp at hx hy; omega),
          ofExps_union (by rw [disjoint_left]; intro x hx hy; simp at hx hy; omega),
          ofExps_range, ofExps_singleton, ofExps_singleton]
      have hPv : ofExps Ps = 1 + X ^ (k' + 3) * Sg (k' + 1) + X ^ (2 * k' + 4 + e) +
          X ^ (2 * k' + 6 + e) * Sg k' + X ^ (4 * k' + 8 + e) + X ^ (4 * k' + 9 + 2 * e) +
          X ^ (5 * k' + 11 + 2 * e) := by
        simp only [Ps]
        repeat rw [ofExps_union (by rw [disjoint_left]; intro x hx hy; simp at hx hy; omega)]
        rw [ofExps_singleton, ofExps_Ico, ofExps_singleton, ofExps_Ico, ofExps_singleton,
          ofExps_singleton, ofExps_singleton, pow_zero]
      refine ⟨ofExps Ps, ofExps Qs, local_of_identity (W := X ^ (3 * k' + 6 + e)) (by omega)
        (by omega) (ofExps_isDigit _) (ofExps_isDigit _)
        (ofExps_ne_zero (j := 0) (by simp only [Ps, mem_union, mem_singleton, true_or]))
        (ofExps_ne_zero (j := 0) (by simp only [Qs, mem_union, mem_range, mem_singleton]; omega)) (pow_ne_zero _ X_ne_zero) ?_⟩
      rw [hQv, hPv]
      have h0 := Sg_mul k'
      rw [Sg_succ, Sg_succ] at *
      unfold Gpoly
      linear_combination (-(1 + X ^ (k' + 2) + X ^ (2 * k' + 5 + e))) * h0
    · -- the boundary `n = 2k`
      set Qs : Finset ℕ := range (k' + 3) ∪ {2 * k' + 4} ∪ {3 * k' + 6} ∪ {4 * k' + 7}
      set Ps : Finset ℕ := {0} ∪ {k' + 2} ∪ Ico (k' + 4) (k' + 4 + k') ∪
        Ico (2 * k' + 5) (2 * k' + 5 + (k' + 1)) ∪ {4 * k' + 7} ∪ {4 * k' + 8} ∪ {5 * k' + 9} ∪
        {5 * k' + 10} ∪ {6 * k' + 11}
      have hQv : ofExps Qs = Sg (k' + 3) + X ^ (2 * k' + 4) + X ^ (3 * k' + 6) +
          X ^ (4 * k' + 7) := by
        simp only [Qs]
        repeat rw [ofExps_union (by rw [disjoint_left]; intro x hx hy; simp at hx hy; omega)]
        rw [ofExps_range, ofExps_singleton, ofExps_singleton, ofExps_singleton]
      have hPv : ofExps Ps = 1 + X ^ (k' + 2) + X ^ (k' + 4) * Sg k' +
          X ^ (2 * k' + 5) * Sg (k' + 1) + X ^ (4 * k' + 7) + X ^ (4 * k' + 8) +
          X ^ (5 * k' + 9) + X ^ (5 * k' + 10) + X ^ (6 * k' + 11) := by
        simp only [Ps]
        repeat rw [ofExps_union (by rw [disjoint_left]; intro x hx hy; simp at hx hy; omega)]
        rw [ofExps_singleton, ofExps_singleton, ofExps_Ico, ofExps_Ico, ofExps_singleton,
          ofExps_singleton, ofExps_singleton, ofExps_singleton, ofExps_singleton, pow_zero]
      refine ⟨ofExps Ps, ofExps Qs, local_of_identity (W := X ^ (2 * k' + 4) + X ^ (3 * k' + 6))
        (by omega) (by omega) (ofExps_isDigit _) (ofExps_isDigit _)
        (ofExps_ne_zero (j := 0) (by simp only [Ps, mem_union, mem_singleton, true_or]))
        (ofExps_ne_zero (j := 0) (by simp only [Qs, mem_union, mem_range, mem_singleton]; omega)) ?_ ?_⟩
      · intro h
        have := congrArg (fun p : ℤ[X] => p.coeff (2 * k' + 4)) h
        rw [coeff_add, coeff_X_pow, coeff_X_pow, coeff_zero, if_pos rfl,
          if_neg (show ¬ (2 * k' + 4 = 3 * k' + 6) by omega)] at this
        norm_num at this
      · rw [hQv, hPv]
        have h0 := Sg_mul k'
        rw [Sg_succ, Sg_succ, Sg_succ] at *
        unfold Gpoly
        linear_combination (-(1 + X ^ (k' + 2) + X ^ (2 * k' + 4)) - X ^ (k' + 3)) * h0

/-- **Theorem 6.1** (summary of the table). -/
theorem types_classification {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((∃ P Q, IsUniversal (Mnk n k) P Q) ↔ (k = 1 ∨ 2 * k ≤ n)) ∧
    ((∃ P Q, IsLocal (Mnk n k) P Q) ↔ 2 ≤ k) ∧
    (∀ P Q, IsUniversal (Mnk n k) P Q → P = Gpoly n k * Q) := by
  refine ⟨?_, ?_, fun P Q hu => universal_eq_G hk hkn hu⟩
  · constructor
    · intro h
      by_contra hc; push_neg at hc
      exact (types_middle (by omega) hkn (by omega)).1 h
    · rintro (rfl | h)
      · exact (types_k_one hkn).1
      · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
        · exact (types_k_one hkn).1
        · exact (types_large h2 h).1
  · constructor
    · intro h; by_contra hc
      have : k = 1 := by omega
      subst this; exact (types_k_one hkn).2 h
    · intro h2
      rcases lt_or_ge n (2 * k) with h | h
      · exact (types_middle h2 hkn h).2
      · exact (types_large h2 h).2

end TernaryQuotients
