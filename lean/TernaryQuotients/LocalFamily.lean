/-
# Explicit finite witnesses for consecutive exponents (Theorem 6.3)

For `N_k = M_{k+1,k} = 4·3^k - 2` we construct `0,1` polynomials `P_k, Q_k` with
`P_k(3) = N_k Q_k(3)`, `deg Q_k = k² - 1`, `deg P_k = k(k+1)`; for `k ≥ 2` the representation
is local, by the division identity `P_k = (t^{k+1} + t^k - 2) Q_k + (3 - t) S_k`.
-/
import TernaryQuotients.Polynomials

namespace TernaryQuotients

open Polynomial Finset

/-- The exponent set of `Q_k = Σ_{j<k} t^{(k+1)j} Σ_{i<k-j} t^i` (formula (6.4)). -/
def QkSet (k : ℕ) : Finset ℕ := (range k).biUnion (fun j => Ico ((k + 1) * j) ((k + 1) * j + (k - j)))

/-- `Q_k`. -/
noncomputable def Qk (k : ℕ) : ℤ[X] := ofExps (QkSet k)

/-- The exponent set of `P_k` (formula (6.5)), `n = k(k+1)`:
`{0} ∪ {k i : 2 ≤ i ≤ k} ∪ {k + (k+1) j : 1 ≤ j ≤ k-2} ∪ {n - 1, n}`. -/
def PkSet (k : ℕ) : Finset ℕ :=
  {0} ∪ (range (k - 1)).image (fun i => k * (i + 2)) ∪
    (range (k - 2)).image (fun j => k + (k + 1) * (j + 1)) ∪ {k * (k + 1) - 1} ∪ {k * (k + 1)}

/-- `P_k` (and `P_1 = 1 + t²`). -/
noncomputable def Pk (k : ℕ) : ℤ[X] := if k = 1 then 1 + X ^ 2 else ofExps (PkSet k)

lemma QkSet_disjoint (k : ℕ) :
    (↑(range k) : Set ℕ).PairwiseDisjoint (fun j => Ico ((k + 1) * j) ((k + 1) * j + (k - j))) := by
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  rw [Function.onFun, disjoint_left]
  intro x hx hy
  simp only [mem_Ico] at hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · have : (k + 1) * (i + 1) ≤ (k + 1) * j := Nat.mul_le_mul_left _ h
    nlinarith [Nat.sub_le k i]
  · have : (k + 1) * (j + 1) ≤ (k + 1) * i := Nat.mul_le_mul_left _ h
    nlinarith [Nat.sub_le k j]

lemma Qk_eq (k : ℕ) : Qk k = ∑ j ∈ range k, X ^ ((k + 1) * j) * Sg (k - j) := by
  rw [Qk, QkSet, ofExps, sum_biUnion (QkSet_disjoint k)]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← ofExps, ofExps_Ico]

lemma Qk_isDigit (k : ℕ) : IsDigitPoly (Qk k) := ofExps_isDigit _

lemma Qk_natDegree {k : ℕ} (hk : 1 ≤ k) : (Qk k).natDegree = k ^ 2 - 1 := by
  apply natDegree_ofExps
  · simp only [QkSet, mem_biUnion, mem_range, mem_Ico]
    refine ⟨k - 1, by omega, ?_, ?_⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel]; ring_nf; omega
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel, show k' + 1 - k' = 1 by omega]; ring_nf; omega
  · intro x hx
    simp only [QkSet, mem_biUnion, mem_range, mem_Ico] at hx
    obtain ⟨j, hj, -, hx⟩ := hx
    have h1 : (k + 1) * j + (k - j) = k * j + k := by
      zify [hj.le]; ring
    have h2 : k * j + k ≤ k * k := by nlinarith
    have : x < k * k := by omega
    rw [sq]; omega

lemma coprime_succ (k : ℕ) : Nat.Coprime k (k + 1) := by
  simp [Nat.coprime_self_add_right]

/-- `P_k` written as in (6.5). -/
lemma Pk_eq {k : ℕ} (hk : 2 ≤ k) :
    Pk k = 1 + ∑ i ∈ range (k - 1), X ^ (k * (i + 2)) +
      ∑ j ∈ range (k - 2), X ^ (k + (k + 1) * (j + 1)) + X ^ (k * (k + 1) - 1) + X ^ (k * (k + 1)) := by
  rw [Pk, if_neg (by omega), PkSet]
  have hk0 : 0 < k := by omega
  have inj1 : Set.InjOn (fun i => k * (i + 2)) ↑(range (k - 1)) := fun a _ b _ h => by
    have := Nat.eq_of_mul_eq_mul_left hk0 h; omega
  have inj2 : Set.InjOn (fun j => k + (k + 1) * (j + 1)) ↑(range (k - 2)) := fun a _ b _ h => by
    have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (by simpa using h); omega
  have dA : Disjoint ({0} : Finset ℕ) ((range (k - 1)).image (fun i => k * (i + 2))) := by
    rw [disjoint_left]; intro x hx hy
    simp only [mem_singleton, mem_image] at hx hy
    obtain ⟨i, -, rfl⟩ := hy; nlinarith
  have dB : Disjoint ({0} ∪ (range (k - 1)).image (fun i => k * (i + 2)))
      ((range (k - 2)).image (fun j => k + (k + 1) * (j + 1))) := by
    rw [disjoint_left]; intro x hx hy
    simp only [mem_union, mem_singleton, mem_image, mem_range] at hx hy
    obtain ⟨j, hj, rfl⟩ := hy
    rcases hx with hx | ⟨i, hi, hx⟩
    · omega
    · -- `k (i+2) = k + (k+1)(j+1)` forces `k ∣ j + 1`
      have e : k * (i + 1) = (k + 1) * (j + 1) := by linarith
      have hdvd : k ∣ (k + 1) * (j + 1) := ⟨i + 1, e.symm⟩
      have := (coprime_succ k).dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) this
      omega
  have dC : Disjoint ({0} ∪ (range (k - 1)).image (fun i => k * (i + 2)) ∪
      (range (k - 2)).image (fun j => k + (k + 1) * (j + 1))) {k * (k + 1) - 1} := by
    rw [disjoint_left]; intro x hx hy
    simp only [mem_union, mem_singleton, mem_image, mem_range] at hx hy
    subst hy
    have h6 : 6 ≤ k * (k + 1) := by nlinarith
    rcases hx with (hx | ⟨i, hi, hx⟩) | ⟨j, hj, hx⟩
    · omega
    · have : i + 2 ≤ k := by omega
      have := Nat.mul_le_mul_left k this
      zify [show 1 ≤ k * (k + 1) by nlinarith] at hx; push_cast at this; nlinarith
    · have : j + 1 ≤ k - 2 := by omega
      have := Nat.mul_le_mul_left (k + 1) this
      zify [show 1 ≤ k * (k + 1) by nlinarith, show 2 ≤ k by omega] at hx this
      nlinarith
  have dD : Disjoint ({0} ∪ (range (k - 1)).image (fun i => k * (i + 2)) ∪
      (range (k - 2)).image (fun j => k + (k + 1) * (j + 1)) ∪ {k * (k + 1) - 1}) {k * (k + 1)} := by
    rw [disjoint_left]; intro x hx hy
    simp only [mem_union, mem_singleton, mem_image, mem_range] at hx hy
    subst hy
    rcases hx with ((hx | ⟨i, hi, hx⟩) | ⟨j, hj, hx⟩) | hx
    · nlinarith
    · have : i + 2 ≤ k := by omega
      have := Nat.mul_le_mul_left k this
      nlinarith
    · have : j + 1 ≤ k - 2 := by omega
      have := Nat.mul_le_mul_left (k + 1) this
      zify [show 2 ≤ k by omega] at this
      zify at hx
      nlinarith
    · have : 1 ≤ k * (k + 1) := by nlinarith
      omega
  rw [ofExps_union dD, ofExps_union dC, ofExps_union dB, ofExps_union dA, ofExps_singleton,
    ofExps_singleton, ofExps_singleton, pow_zero, ofExps, ofExps, sum_image inj1, sum_image inj2]

lemma Pk_isDigit (k : ℕ) : IsDigitPoly (Pk k) := by
  unfold Pk
  split_ifs
  · intro i
    simp only [coeff_add, coeff_one, coeff_X_pow]
    by_cases h0 : i = 0 <;> by_cases h2 : i = 2 <;> simp [h0, h2] <;> omega
  · exact ofExps_isDigit _

lemma Pk_natDegree {k : ℕ} (hk : 1 ≤ k) : (Pk k).natDegree = k * (k + 1) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · rw [Pk, if_pos rfl]
    rw [show (1 : ℤ[X]) + X ^ 2 = ofExps {0, 2} by simp [ofExps]]
    exact natDegree_ofExps (by simp) (by simp)
  · rw [Pk, if_neg (by omega)]
    apply natDegree_ofExps (by simp [PkSet])
    intro x hx
    simp only [PkSet, mem_union, mem_singleton, mem_image, mem_range] at hx
    rcases hx with (((hx | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | hx) | hx
    · omega
    · have : i + 2 ≤ k + 1 := by omega
      exact Nat.mul_le_mul_left k this
    · have : j + 1 ≤ k - 2 := by omega
      have := Nat.mul_le_mul_left (k + 1) this
      zify [show 2 ≤ k by omega] at this ⊢
      nlinarith
    · omega
    · omega

/-- The division identity (6.6): `P_k = (t^{k+1} + t^k - 2) Q_k + (3 - t) S_k` for `k ≥ 2`. -/
theorem Pk_division {k : ℕ} (hk : 2 ≤ k) :
    Pk k = (X ^ (k + 1) + X ^ k - 2) * Qk k + (3 - X) * Sg k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  set k := k' + 2 with hkdef
  set A : ℤ[X] := ∑ j ∈ range k, X ^ (k * (j + 1))
  set Bs : ℤ[X] := ∑ j ∈ range k, X ^ ((k + 1) * j)
  -- (6.4'): `(t - 1) Q_k = Σ t^{k i} - Σ t^{(k+1)j}`
  have f1 : (X - 1) * Qk k = A - Bs := by
    rw [Qk_eq, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ k := (mem_range.1 hj).le
    have e : (k + 1) * j + (k - j) = k * (j + 1) := by zify [hj']; ring
    rw [show (X - 1) * (X ^ ((k + 1) * j) * Sg (k - j)) = X ^ ((k + 1) * j) * (Sg (k - j) * (X - 1))
      by ring, Sg_mul, mul_sub, ← pow_add, e, mul_one]
  have f2 : (X ^ k - 1) * A = X ^ (k * (k + 1)) - X ^ k := by
    have h := geom_sum_mul ((X : ℤ[X]) ^ k) k
    have eA : A = X ^ k * ∑ j ∈ range k, ((X : ℤ[X]) ^ k) ^ j := by
      rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_); rw [← pow_mul, ← pow_add]; ring_nf
    rw [eA]
    calc ((X : ℤ[X]) ^ k - 1) * (X ^ k * ∑ j ∈ range k, ((X : ℤ[X]) ^ k) ^ j)
        = X ^ k * ((∑ j ∈ range k, ((X : ℤ[X]) ^ k) ^ j) * (X ^ k - 1)) := by ring
      _ = X ^ k * ((X ^ k) ^ k - 1) := by rw [h]
      _ = X ^ (k * (k + 1)) - X ^ k := by rw [← pow_mul]; ring
  have f3 : (X ^ (k + 1) - 1) * Bs = X ^ (k * (k + 1)) - 1 := by
    have := geom_sum_mul ((X : ℤ[X]) ^ (k + 1)) k
    have eB : Bs = ∑ j ∈ range k, (X ^ (k + 1)) ^ j := by
      refine sum_congr rfl (fun j _ => ?_); rw [← pow_mul]
    rw [eB, mul_comm, this, ← pow_mul, mul_comm (k + 1)]
  have f4 := Sg_mul k
  -- `P_k = 1 + A + t^k Bs - 2 t^k + t^n`
  have hP : Pk k = 1 + A + X ^ k * Bs - 2 * X ^ k + X ^ (k * (k + 1)) := by
    rw [Pk_eq (by omega)]
    have eA : A = X ^ k + ∑ i ∈ range (k - 1), X ^ (k * (i + 2)) := by
      simp only [A, hkdef, show k' + 2 - 1 = k' + 1 by omega]
      rw [sum_range_succ']; ring_nf
    have eC : X ^ k * Bs = X ^ k + ∑ j ∈ range (k - 2), X ^ (k + (k + 1) * (j + 1)) +
        X ^ (k * (k + 1) - 1) := by
      simp only [Bs, hkdef, show k' + 2 - 2 = k' by omega, mul_sum]
      rw [sum_range_succ, sum_range_succ', ← pow_add, ← pow_add]
      have : k' + 2 + (k' + 2 + 1) * (k' + 1) = (k' + 2) * (k' + 2 + 1) - 1 := by ring_nf; omega
      rw [this]
      simp only [pow_add, mul_zero, pow_zero, mul_one]
      ring
    rw [eA, eC]; ring
  -- multiply by `t - 1` and cancel
  have hX1 : (X - 1 : ℤ[X]) ≠ 0 := X_sub_C_ne_zero 1
  apply mul_left_cancel₀ hX1
  rw [hP]
  linear_combination (-(X ^ (k + 1) + X ^ k - 2 : ℤ[X])) * f1 - (3 - X) * f4 -
    (1 + X) * f2 + 2 * f3

/-- **Theorem 6.3.** For `k ≥ 1`, `P_k(3) = N_k Q_k(3)` with `deg Q_k = k² - 1`,
`deg P_k = k(k+1)`; for `k ≥ 2` the representation is local. -/
theorem local_family {k : ℕ} (hk : 1 ≤ k) :
    IsRep (4 * 3 ^ k - 2) (Pk k) (Qk k) ∧ (Qk k).natDegree = k ^ 2 - 1 ∧
      (Pk k).natDegree = k * (k + 1) ∧ (2 ≤ k → IsLocal (4 * 3 ^ k - 2) (Pk k) (Qk k)) := by
  have hN : ((4 * 3 ^ k - 2 : ℕ) : ℤ) = 4 * 3 ^ k - 2 := by
    have : 2 ≤ 4 * 3 ^ k := by have := Nat.one_le_pow k 3 (by norm_num); omega
    push_cast [this]; ring
  have hPne : Pk k ≠ 0 := fun h => by
    have := Pk_natDegree hk; rw [h] at this; simp at this; nlinarith
  have hQne : Qk k ≠ 0 := ofExps_ne_zero (j := 0) (by simp [QkSet]; omega)
  have hrep : IsRep (4 * 3 ^ k - 2) (Pk k) (Qk k) := by
    refine ⟨Pk_isDigit k, Qk_isDigit k, hPne, hQne, ?_⟩
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · rw [Pk, if_pos rfl, hN]
      have : Qk 1 = 1 := by simp [Qk, QkSet, ofExps]
      rw [this]; norm_num
    · rw [Pk_division hk2, hN]
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat]
      ring
  refine ⟨hrep, Qk_natDegree hk, Pk_natDegree hk, fun hk2 => ⟨hrep, fun hd => ?_⟩⟩
  -- `N_k = M_{k+1,k}` and `k < k + 1 < 2k`: no universal representation exists
  have hM : 4 * 3 ^ k - 2 = Mnk (k + 1) k := by unfold Mnk; rw [pow_succ]; omega
  rw [hM] at hrep
  exact (types_middle hk2 (by omega) (by omega)).1 ⟨Pk k, Qk k, hrep, hd⟩

/-- For `k = 2` the construction gives the witness `31` of `34`. -/
example : (Qk 2).eval 3 = 31 ∧ (Pk 2).eval 3 = 34 * 31 := by
  have hQ : Qk 2 = 1 + X + X ^ 3 := by
    rw [Qk_eq]; simp [Sg, sum_range_succ] <;> ring
  have hP : Pk 2 = (X ^ 3 + X ^ 2 - 2) * Qk 2 + (3 - X) * Sg 2 := Pk_division le_rfl
  rw [hP, hQ]; norm_num [Sg, sum_range_succ]

end TernaryQuotients
