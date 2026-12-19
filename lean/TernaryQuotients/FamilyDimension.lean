/-
# Positive dimension for the sporadic family (Section 5): Theorem 5.1, Corollary 5.3,
# and the finite-witness construction of Section 3.4

* `V ⊆ ℋ`: a witness `N` puts `M` in `ℋ`, with `dim_H C(1,M) ≥ (log₃ 2)/r`
  (Lagarias, Theorem 1.9);
* Theorem 5.1: for every `k ≥ 0` there is a compact subset of `C(1, M_k)` of Hausdorff
  dimension exactly `d_k`, the root of `3^{-m_k d} + 3^{-L_k d} = 1`; hence
  `M_k ∈ ℋ ∖ 𝒱`, and `d_k ≥ (log₃ ϑ)/m_k` with equality exactly for `k = 0`;
* Corollary 5.3: `3^r M_k ∈ ℱ ∩ (ℋ ∖ 𝒱)`.
-/
import TernaryQuotients.Dimension
import TernaryQuotients.Family

namespace TernaryQuotients

open Real

/-! ## The root `d` of `3^{-md} + 3^{-Ld} = 1` -/

/-- `f(d) = 3^{-md} + 3^{-Ld}`. -/
noncomputable def rootFn (m L : ℕ) (d : ℝ) : ℝ := (3 : ℝ) ^ (-(m * d)) + (3 : ℝ) ^ (-(L * d))

lemma rootFn_strictAnti {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) : StrictAnti (rootFn m L) := by
  intro x y hxy
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold rootFn
  have h1 : (3 : ℝ) ^ (-(m * y)) < (3 : ℝ) ^ (-(m * x)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  have h2 : (3 : ℝ) ^ (-(L * y)) < (3 : ℝ) ^ (-(L * x)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  linarith

lemma rootFn_continuous (m L : ℕ) : Continuous (rootFn m L) := by
  unfold rootFn
  exact (continuous_const.rpow (by fun_prop) (fun _ => Or.inl (by norm_num))).add
    (continuous_const.rpow (by fun_prop) (fun _ => Or.inl (by norm_num)))

/-- Existence and uniqueness of `d > 0` with `3^{-md} + 3^{-Ld} = 1`. -/
theorem exists_unique_root {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ∃! d : ℝ, 0 < d ∧ rootFn m L d = 1 := by
  have h0 : rootFn m L 0 = 2 := by simp [rootFn]; norm_num
  have h1 : rootFn m L 1 < 1 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have c : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by rw [Real.rpow_neg_one]; norm_num
    have a : (3 : ℝ) ^ (-((m : ℝ) * 1)) ≤ 1 / 3 := by
      rw [← c]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have b : (3 : ℝ) ^ (-((L : ℝ) * 1)) ≤ 1 / 3 := by
      rw [← c]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    show (3 : ℝ) ^ (-((m : ℝ) * 1)) + (3 : ℝ) ^ (-((L : ℝ) * 1)) < 1
    linarith
  obtain ⟨d, hd, hdv⟩ : ∃ d ∈ Set.Icc (0 : ℝ) 1, rootFn m L d = 1 :=
    intermediate_value_Icc' (by norm_num) (rootFn_continuous m L).continuousOn
      ⟨h1.le, by rw [h0]; norm_num⟩
  refine ⟨d, ⟨lt_of_le_of_ne hd.1 (fun h => by rw [← h, h0] at hdv; norm_num at hdv), hdv⟩, ?_⟩
  rintro d' ⟨-, hd'⟩
  exact (rootFn_strictAnti hm hL).injective (hd'.trans hdv.symm)

/-- The comparison with `ϑ`, the root of `ϑ⁴ - ϑ³ - 1 = 0` (formula (5.2)): if `L ≤ 4m` then
`d ≥ (log₃ ϑ)/m`, strictly if `L < 4m`. -/
theorem root_ge_theta {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (hLm : L ≤ 4 * m) {d : ℝ}
    (hd : rootFn m L d = 1) {ϑ : ℝ} (hϑ : 1 < ϑ) (hϑ4 : ϑ ^ 4 - ϑ ^ 3 - 1 = 0) :
    Real.logb 3 ϑ / m ≤ d ∧ (L < 4 * m → Real.logb 3 ϑ / m < d) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hϑ0 : 0 < ϑ := by linarith
  have e1 : (3 : ℝ) ^ (-(m * (Real.logb 3 ϑ / m))) = ϑ⁻¹ := by
    rw [show (m : ℝ) * (Real.logb 3 ϑ / m) = Real.logb 3 ϑ by field_simp,
      Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hϑ0]
  have e2 : (3 : ℝ) ^ (-(L * (Real.logb 3 ϑ / m))) = ϑ ^ (-(L / m : ℝ)) := by
    rw [show -((L : ℝ) * (Real.logb 3 ϑ / m)) = Real.logb 3 ϑ * (-(L / m : ℝ)) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hϑ0]
  have hsum : ϑ⁻¹ + ϑ ^ (-(4 : ℝ)) = 1 := by
    rw [Real.rpow_neg hϑ0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp; linarith
  have hLm' : (L / m : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hm']; exact_mod_cast (by omega : L ≤ 4 * m)
  have hge : 1 ≤ rootFn m L (Real.logb 3 ϑ / m) := by
    unfold rootFn; rw [e1, e2]
    have : ϑ ^ (-(4 : ℝ)) ≤ ϑ ^ (-(L / m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hϑ.le (by linarith)
    linarith
  constructor
  · by_contra h; push_neg at h
    have := rootFn_strictAnti hm hL h
    linarith
  · intro hlt
    have hlt' : (L / m : ℝ) < 4 := by
      rw [div_lt_iff₀ hm']; exact_mod_cast hlt
    have hgt : 1 < rootFn m L (Real.logb 3 ϑ / m) := by
      unfold rootFn; rw [e1, e2]
      have : ϑ ^ (-(4 : ℝ)) < ϑ ^ (-(L / m : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hϑ (by linarith)
      linarith
    by_contra h; push_neg at h
    rcases h.lt_or_eq with h | h
    · have := rootFn_strictAnti hm hL h; linarith
    · rw [h] at hd; linarith

/-! ## Finite witnesses give positive dimension (Section 3.4) -/

/-- The two-word system `{0^r, N}` of a witness `N ≡ 1 (mod 3)`. -/
def witnessSystem {M N r : ℕ} (hr : 1 ≤ r) (hN3 : N % 3 = 1) (hND : N ∈ D) (hMN : M * N ∈ D)
    (hNr : N < 3 ^ r) (hMNr : M * N < 3 ^ r) : TwoWord M where
  c := 0
  E := 0
  Eo := 0
  e := 0
  A := 0
  Ao := 0
  m := r
  B := N
  Bo := M * N
  L := r
  hE := by simp
  hA := by simp
  hB := by simp
  hED := zero_mem_D
  hEoD := zero_mem_D
  hAD := zero_mem_D
  hAoD := zero_mem_D
  hBD := hND
  hBoD := hMN
  hElt := by simp
  hEolt := by simp
  hAlt := by positivity
  hAolt := by positivity
  hBlt := hNr
  hBolt := hMNr
  hm := hr
  hL := hr
  hdig := by simp [hN3]

/-- **A witness puts `M` in `ℋ`** (Section 3.4, Lagarias's Theorem 1.9): `C(1,M)` contains a
compact set of dimension `(log₃ 2)/r`. -/
theorem dimH_of_witness {M : ℕ} (hV : M ∈ V) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ K ⊆ C1 M, IsCompact K ∧ dimH K = ENNReal.ofReal (Real.logb 3 2 / r) := by
  obtain ⟨hM, N₀, hN₀, hND₀, hMN₀⟩ := hV
  -- normalize the witness
  obtain ⟨v, N, rfl, hN3'⟩ := exists_pow_mul hN₀
  have hND : N ∈ D := (mem_D_pow_mul v).1 hND₀
  have hMN : M * N ∈ D := (mem_D_pow_mul v).1 (by rw [← mul_assoc, mul_comm (3 ^ v) M, mul_assoc]; exact hMN₀)
  have hN3 : N % 3 = 1 := by have := mod_three_le_one_of_mem_D hND; omega
  set r := N + M * N + 1
  have hNr : N < 3 ^ r := lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num)).le
  have hMNr : M * N < 3 ^ r := lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by norm_num)).le
  have hr : 1 ≤ r := by omega
  refine ⟨r, hr, (witnessSystem hr hN3 hND hMN hNr hMNr).exists_compact_dimH _ ?_ ?_⟩
  · apply div_pos (Real.logb_pos (by norm_num) (by norm_num)); exact_mod_cast hr
  · show (3 : ℝ) ^ (-((r : ℝ) * (Real.logb 3 2 / r))) + (3 : ℝ) ^ (-((r : ℝ) * (Real.logb 3 2 / r))) = 1
    have hr' : (r : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hr', Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num

/-- `𝒱 ⊆ ℋ`. -/
theorem V_subset_H : V ⊆ Hset := by
  intro M hV
  obtain ⟨r, hr, K, hK, -, hdim⟩ := dimH_of_witness hV
  refine ⟨hV.1, lt_of_lt_of_le ?_ (dimH_mono hK)⟩
  rw [hdim, ENNReal.ofReal_pos]
  apply div_pos (Real.logb_pos (by norm_num) (by norm_num)); exact_mod_cast hr

/-! ## Theorem 5.1 -/

/-- The parameters `(m_k, L_k)`. -/
def mK (k : ℕ) : ℕ := if k = 0 then 3 else 4 * k + 3
def LK (k : ℕ) : ℕ := if k = 0 then 12 else 12 * k + 6

/-- Concatenation keeps the bound. -/
lemma concat_lt_pow {x y r s : ℕ} (hx : x < 3 ^ r) (hy : y < 3 ^ s) : x + 3 ^ r * y < 3 ^ (r + s) := by
  rw [pow_add]
  have : 3 ^ r * y + 3 ^ r ≤ 3 ^ r * 3 ^ s := by nlinarith
  omega

/-- The repeated block `v v ⋯ v` (`j` copies, each four ternary digits). -/
def repBlk (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => v + 81 * repBlk v j

lemma repBlk_spec {v : ℕ} (hv : v ∈ D) (hv81 : v < 81) (j : ℕ) :
    repBlk v j ∈ D ∧ repBlk v j < 3 ^ (4 * j) ∧ 80 * repBlk v j + v = v * 81 ^ j := by
  induction j with
  | zero => simp [repBlk, zero_mem_D]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simpa [repBlk] using concat_mem_D 4 hv (by norm_num; omega) h1
    · have := concat_lt_pow (r := 4) (s := 4 * j) (by norm_num; omega) h2
      simpa [repBlk, show 4 + 4 * j = 4 * (j + 1) by ring] using this
    · simp only [repBlk, pow_succ]; nlinarith

/-! ### `k = 0`: `M = 601` -/

/-- The return system of Section 5.2 for `M_0 = 601`. -/
def tw0 : TwoWord (Mk 0) where
  c := 69
  E := 6817
  Eo := 22636
  e := 10
  A := 3
  Ao := 9
  m := 3
  B := 61354
  Bo := 204394
  L := 12
  hE := by decide
  hA := by decide
  hB := by decide
  hED := by decide
  hEoD := by decide
  hAD := by decide
  hAoD := by decide
  hBD := by decide
  hBoD := by decide
  hElt := by norm_num
  hEolt := by norm_num
  hAlt := by norm_num
  hAolt := by norm_num
  hBlt := by norm_num
  hBolt := by norm_num
  hm := by norm_num
  hL := by norm_num
  hdig := by decide

/-! ### `k = 1` -/

/-- The return system of Section 5.3 for `k = 1`, `M_1 = 50281`. -/
def tw1 : TwoWord (Mk 1) where
  c := 69 * 81
  E := 387598693
  Eo := 1211865544
  e := 20
  A := 3 * 81
  Ao := 9 * 81
  m := 7
  B := 43067407
  Bo := 179183935
  L := 18
  hE := by norm_num [Mk]
  hA := by norm_num [Mk]
  hB := by norm_num [Mk]
  hED := by decide
  hEoD := by decide
  hAD := by decide
  hAoD := by decide
  hBD := by decide
  hBoD := by decide
  hElt := by norm_num
  hEolt := by norm_num
  hAlt := by norm_num
  hAolt := by norm_num
  hBlt := by norm_num
  hBolt := by norm_num
  hm := by norm_num
  hL := by norm_num
  hdig := by decide

/-! ### `k ≥ 2` -/

lemma catD {x y r s : ℕ} (hx : x ∈ D) (hxr : x < 3 ^ r) (hy : y ∈ D) (hys : y < 3 ^ s) :
    x + 3 ^ r * y ∈ D ∧ x + 3 ^ r * y < 3 ^ (r + s) :=
  ⟨concat_mem_D r hx hxr hy, concat_lt_pow hxr hys⟩

lemma powD (r : ℕ) : 3 ^ r ∈ D ∧ 3 ^ r < 3 ^ (r + 1) :=
  ⟨pow_mem_D r, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

lemma rep4 (n : ℕ) : repBlk 4 n ∈ D ∧ repBlk 4 n < 3 ^ (4 * n) ∧ 20 * repBlk 4 n + 1 = 3 ^ (4 * n) := by
  obtain ⟨h1, h2, h3⟩ := repBlk_spec (v := 4) (by decide) (by norm_num) n
  refine ⟨h1, h2, ?_⟩
  rw [pow_mul]; norm_num at h3 ⊢; omega

lemma rep12 (n : ℕ) :
    repBlk 12 n ∈ D ∧ repBlk 12 n < 3 ^ (4 * n) ∧ 20 * repBlk 12 n + 3 = 3 * 3 ^ (4 * n) := by
  obtain ⟨h1, h2, h3⟩ := repBlk_spec (v := 12) (by decide) (by norm_num) n
  refine ⟨h1, h2, ?_⟩
  rw [pow_mul]; norm_num at h3 ⊢; omega

/-- The value `p` of the entry prefix `P = (1100)^k 111 0^{4k} 1 0^{4k+2}` (formula (5.3)). -/
def pv (k : ℕ) : ℕ := repBlk 4 k + 3 ^ (4 * k) * (13 + 3 ^ 3 * 3 ^ (4 * k))

/-- The output `q` of the entry prefix, for `k = j + 2`, from its base-`81` digits. -/
def qv (j : ℕ) : ℕ :=
  1 + 3 ^ (4 * (j + 2)) * (36 + 3 ^ 8 * (repBlk 4 j + 3 ^ (4 * j) * (31 + 3 ^ 4 * (12 + 3 ^ 4 * 1))))

/-- The value `b` of the long return word
`B = (1100)^{k-1} 11010110 (0110)^{k-1} 01 0^{4k+2} 10`, for `k = i + 1`. -/
def bv (i : ℕ) : ℕ :=
  repBlk 4 i + 3 ^ (4 * i) * (1003 + 3 ^ 8 * (repBlk 12 i + 3 ^ (4 * i) * (3 + 3 ^ 2 * 3 ^ (4 * (i + 1) + 2))))

/-- The output `z` of the long return word (formula (5.7)), for `k = i + 1 ≥ 2`. -/
def zv (i : ℕ) : ℕ :=
  1 + 3 ^ (4 * i) * (27 + 3 ^ 4 * (37 + 3 ^ 4 * (repBlk 4 i + 3 ^ (4 * i) *
    (13 + 3 ^ 4 * (13 + 3 ^ 4 * (repBlk 12 i + 3 ^ (4 * i) * 4))))))

lemma pv_spec (k : ℕ) : pv k ∈ D ∧ pv k < 3 ^ (8 * k + 4) := by
  obtain ⟨a1, a2, -⟩ := rep4 k
  obtain ⟨b1, b2⟩ := powD (4 * k)
  obtain ⟨c1, c2⟩ := catD (x := 13) (r := 3) (by decide) (by norm_num) b1 b2
  obtain ⟨d1, d2⟩ := catD a1 a2 c1 c2
  refine ⟨d1, lt_of_lt_of_le d2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

lemma qv_spec (j : ℕ) : qv j ∈ D ∧ qv j < 3 ^ (8 * (j + 2) + 9) := by
  obtain ⟨a1, a2, -⟩ := rep4 j
  obtain ⟨c1, c2⟩ := catD (x := 12) (r := 4) (y := 1) (s := 1) (by decide) (by norm_num) one_mem_D
    (by norm_num)
  obtain ⟨d1, d2⟩ := catD (x := 31) (r := 4) (by decide) (by norm_num) c1 c2
  obtain ⟨e1, e2⟩ := catD a1 a2 d1 d2
  obtain ⟨f1, f2⟩ := catD (x := 36) (r := 8) (by decide) (by norm_num) e1 e2
  obtain ⟨g1, g2⟩ := catD (x := 1) (r := 4 * (j + 2)) one_mem_D (Nat.one_lt_pow (by omega)
    (by norm_num)) f1 f2
  exact ⟨g1, lt_of_lt_of_le g2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

lemma bv_spec (i : ℕ) : bv i ∈ D ∧ bv i < 3 ^ (8 * i + 4 * (i + 1) + 13) := by
  obtain ⟨a1, a2, -⟩ := rep4 i
  obtain ⟨a3, a4, -⟩ := rep12 i
  obtain ⟨b1, b2⟩ := powD (4 * (i + 1) + 2)
  obtain ⟨c1, c2⟩ := catD (x := 3) (r := 2) (by decide) (by norm_num) b1 b2
  obtain ⟨d1, d2⟩ := catD a3 a4 c1 c2
  obtain ⟨e1, e2⟩ := catD (x := 1003) (r := 8) (by decide) (by norm_num) d1 d2
  obtain ⟨f1, f2⟩ := catD a1 a2 e1 e2
  exact ⟨f1, lt_of_lt_of_le f2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

lemma zv_spec (i : ℕ) (hi : 1 ≤ i) : zv i ∈ D ∧ zv i < 3 ^ (12 * i + 18) := by
  obtain ⟨a1, a2, -⟩ := rep4 i
  obtain ⟨a3, a4, -⟩ := rep12 i
  obtain ⟨b1, b2⟩ := catD (y := 4) (s := 2) a3 a4 (by decide) (by norm_num)
  obtain ⟨c1, c2⟩ := catD (x := 13) (r := 4) (by decide) (by norm_num) b1 b2
  obtain ⟨d1, d2⟩ := catD (x := 13) (r := 4) (by decide) (by norm_num) c1 c2
  obtain ⟨e1, e2⟩ := catD a1 a2 d1 d2
  obtain ⟨f1, f2⟩ := catD (x := 37) (r := 4) (by decide) (by norm_num) e1 e2
  obtain ⟨g1, g2⟩ := catD (x := 27) (r := 4) (by decide) (by norm_num) f1 f2
  obtain ⟨h1, h2⟩ := catD (x := 1) (r := 4 * i) one_mem_D (Nat.one_lt_pow (by omega) (by norm_num))
    g1 g2
  exact ⟨h1, lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

lemma Mk_cast (k : ℕ) : ((Mk k : ℕ) : ℤ) = 621 * 3 ^ (4 * k) - 20 := by
  have : 20 ≤ 621 * 3 ^ (4 * k) := by have := Nat.one_le_pow (4 * k) 3 (by norm_num); omega
  rw [Mk, Nat.cast_sub this]; push_cast; ring

/-- The entry identity (5.4)–(5.5): `M [P10] = [P_out 01] + 3^{L+2} c`. -/
lemma twk_hE (j : ℕ) :
    Mk (j + 2) * (pv (j + 2) + 3 ^ (12 * (j + 2) + 6)) =
      (qv j + 3 ^ (12 * (j + 2) + 7)) + 3 ^ (12 * (j + 2) + 8) * (69 * 3 ^ (4 * (j + 2))) := by
  have h1 := (rep4 (j + 2)).2.2
  have h2 := (rep4 j).2.2
  have h1' : (20 * repBlk 4 (j + 2) + 1 : ℤ) = 3 ^ (4 * (j + 2)) := by exact_mod_cast h1
  have h2' : (20 * repBlk 4 j + 1 : ℤ) = 3 ^ (4 * j) := by exact_mod_cast h2
  apply Nat.cast_injective (R := ℤ)
  push_cast [Mk_cast, pv, qv]
  have key : (20 : ℤ) * ((621 * 3 ^ (4 * (j + 2)) - 20) * (repBlk 4 (j + 2) +
      3 ^ (4 * (j + 2)) * (13 + 3 ^ 3 * 3 ^ (4 * (j + 2))) + 3 ^ (12 * (j + 2) + 6))) =
      20 * (1 + 3 ^ (4 * (j + 2)) * (36 + 3 ^ 8 * (repBlk 4 j + 3 ^ (4 * j) *
        (31 + 3 ^ 4 * (12 + 3 ^ 4 * 1)))) + 3 ^ (12 * (j + 2) + 7) +
        3 ^ (12 * (j + 2) + 8) * (69 * 3 ^ (4 * (j + 2)))) := by
    linear_combination (621 * 3 ^ (4 * (j + 2)) - 20 : ℤ) * h1' - 6561 * 3 ^ (4 * (j + 2)) * h2'
  exact mul_left_cancel₀ (by norm_num) key

/-- The long cycle identity (5.7): `M b + c = z + 3^L c`. -/
lemma twk_hB (j : ℕ) :
    Mk (j + 2) * bv (j + 1) + 69 * 3 ^ (4 * (j + 2)) =
      zv (j + 1) + 3 ^ (12 * (j + 2) + 6) * (69 * 3 ^ (4 * (j + 2))) := by
  have g1 := (rep4 (j + 1)).2.2
  have g2 := (rep12 (j + 1)).2.2
  have g1' : (20 * repBlk 4 (j + 1) + 1 : ℤ) = 3 ^ (4 * (j + 1)) := by exact_mod_cast g1
  have g2' : (20 * repBlk 12 (j + 1) + 3 : ℤ) = 3 * 3 ^ (4 * (j + 1)) := by exact_mod_cast g2
  apply Nat.cast_injective (R := ℤ)
  push_cast [Mk_cast, bv, zv]
  apply mul_left_cancel₀ (show (20 : ℤ) ≠ 0 by norm_num)
  linear_combination (-(6561 * 3 ^ (4 * (j + 1)) - 621 * (81 * 3 ^ (4 * (j + 1))) + 20) : ℤ) * g1' +
    (-6561 * 3 ^ (4 * (j + 1)) * (6561 * 3 ^ (4 * (j + 1)) - 621 * (81 * 3 ^ (4 * (j + 1))) + 20) : ℤ) * g2'

/-- The return system of Section 5.3 for `k = j + 2 ≥ 2`. -/
def twk (j : ℕ) : TwoWord (Mk (j + 2)) where
  c := 69 * 3 ^ (4 * (j + 2))
  E := pv (j + 2) + 3 ^ (12 * (j + 2) + 6)
  Eo := qv j + 3 ^ (12 * (j + 2) + 7)
  e := 12 * (j + 2) + 8
  A := 3 ^ (4 * (j + 2) + 1)
  Ao := 3 ^ (4 * (j + 2) + 2)
  m := 4 * (j + 2) + 3
  B := bv (j + 1)
  Bo := zv (j + 1)
  L := 12 * (j + 2) + 6
  hE := twk_hE j
  hA := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Mk_cast]; ring
  hB := twk_hB j
  hED := by
    simpa using concat_mem_D (12 * (j + 2) + 6) (pv_spec (j + 2)).1
      ((pv_spec (j + 2)).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) one_mem_D
  hEoD := by
    have := concat_mem_D (12 * (j + 2) + 6) (qv_spec j).1
      ((qv_spec j).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) (show 3 ∈ D by decide)
    rwa [show 3 ^ (12 * (j + 2) + 6) * 3 = 3 ^ (12 * (j + 2) + 7) by ring] at this
  hAD := pow_mem_D _
  hAoD := pow_mem_D _
  hBD := (bv_spec (j + 1)).1
  hBoD := (zv_spec (j + 1) (by omega)).1
  hElt := by
    have := concat_lt_pow (x := pv (j + 2)) (y := 1) (r := 12 * (j + 2) + 6) (s := 2)
      ((pv_spec (j + 2)).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) (by norm_num)
    simpa [show 12 * (j + 2) + 6 + 2 = 12 * (j + 2) + 8 by ring] using this
  hEolt := by
    have := concat_lt_pow (x := qv j) (y := 3) (r := 12 * (j + 2) + 6) (s := 2)
      ((qv_spec j).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) (by norm_num)
    rwa [show 3 ^ (12 * (j + 2) + 6) * 3 = 3 ^ (12 * (j + 2) + 7) by ring,
      show 12 * (j + 2) + 6 + 2 = 12 * (j + 2) + 8 by ring] at this
  hAlt := Nat.pow_lt_pow_right (by norm_num) (by omega)
  hAolt := Nat.pow_lt_pow_right (by norm_num) (by omega)
  hBlt := (bv_spec (j + 1)).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  hBolt := (zv_spec (j + 1) (by omega)).2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  hm := by omega
  hL := by omega
  hdig := by
    have hA3 : 3 ^ (4 * (j + 2) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    have hB3 : bv (j + 1) % 3 = 1 := by
      unfold bv
      rw [show repBlk 4 (j + 1) = 4 + 81 * repBlk 4 j from rfl]
      obtain ⟨u, hu⟩ : 3 ∣ 3 ^ (4 * (j + 1)) := dvd_pow_self 3 (by omega)
      rw [hu, show 4 + 81 * repBlk 4 j + 3 * u * (1003 + 3 ^ 8 * (repBlk 12 (j + 1) + 3 * u *
        (3 + 3 ^ 2 * 3 ^ (4 * (j + 1 + 1) + 2)))) = 1 + 3 * (1 + 27 * repBlk 4 j + u * (1003 + 3 ^ 8 *
        (repBlk 12 (j + 1) + 3 * u * (3 + 3 ^ 2 * 3 ^ (4 * (j + 1 + 1) + 2))))) by ring,
        Nat.add_mul_mod_self_left]
    rw [hA3, hB3]; norm_num

/-! ### Theorem 5.1 -/

/-- The return system for every `k`. -/
def twK : (k : ℕ) → TwoWord (Mk k)
  | 0 => tw0
  | 1 => tw1
  | j + 2 => twk j

lemma twK_m (k : ℕ) : (twK k).m = mK k := by
  rcases k with _ | _ | j
  · rfl
  · rfl
  · simp [twK, twk, mK]

lemma twK_L (k : ℕ) : (twK k).L = LK k := by
  rcases k with _ | _ | j
  · rfl
  · rfl
  · simp [twK, twk, LK]

lemma mK_pos (k : ℕ) : 1 ≤ mK k := by unfold mK; split_ifs <;> omega
lemma LK_pos (k : ℕ) : 1 ≤ LK k := by unfold LK; split_ifs <;> omega

/-- **Theorem 5.1 (dimension of an explicit subsystem).** For every `k ≥ 0` and the root
`d_k > 0` of `3^{-m_k d} + 3^{-L_k d} = 1`, there is a compact subset of `C(1, M_k)` of Hausdorff
dimension exactly `d_k`. -/
theorem family_subsystem (k : ℕ) {d : ℝ} (hd : 0 < d) (hroot : rootFn (mK k) (LK k) d = 1) :
    ∃ K ⊆ C1 (Mk k), IsCompact K ∧ dimH K = ENNReal.ofReal d := by
  apply (twK k).exists_compact_dimH d hd
  rw [twK_m, twK_L]; exact hroot

/-- `d_k > 0` exists, and `dim_H C(1, M_k) ≥ d_k > 0`; consequently `M_k ∈ ℋ ∖ 𝒱`. -/
theorem Mk_mem_H_diff_V (k : ℕ) : Mk k ∈ Hset ∧ Mk k ∉ V := by
  obtain ⟨d, ⟨hd, hroot⟩, -⟩ := exists_unique_root (mK_pos k) (LK_pos k)
  obtain ⟨K, hK, -, hdim⟩ := family_subsystem k hd hroot
  refine ⟨⟨Mk_pos k, lt_of_lt_of_le ?_ (dimH_mono hK)⟩, Mk_not_mem_V k⟩
  rw [hdim, ENNReal.ofReal_pos]; exact hd

theorem dimH_C1_Mk_ge (k : ℕ) {d : ℝ} (hd : 0 < d) (hroot : rootFn (mK k) (LK k) d = 1) :
    ENNReal.ofReal d ≤ dimH (C1 (Mk k)) := by
  obtain ⟨K, hK, -, hdim⟩ := family_subsystem k hd hroot
  exact hdim ▸ dimH_mono hK

/-- **Theorem 5.1, formula (5.2).** With `ϑ > 1` the root of `ϑ⁴ - ϑ³ - 1 = 0`,
`d_k ≥ (log₃ ϑ)/m_k`, with equality for `k = 0` and strict inequality for `k ≥ 1`. -/
theorem family_theta (k : ℕ) {d : ℝ} (hroot : rootFn (mK k) (LK k) d = 1)
    {ϑ : ℝ} (hϑ : 1 < ϑ) (hϑ4 : ϑ ^ 4 - ϑ ^ 3 - 1 = 0) :
    Real.logb 3 ϑ / mK k ≤ d ∧ (k = 0 → d = Real.logb 3 ϑ / mK k) ∧
      (1 ≤ k → Real.logb 3 ϑ / mK k < d) := by
  have hLm : LK k ≤ 4 * mK k := by unfold LK mK; split_ifs <;> omega
  obtain ⟨h1, h2⟩ := root_ge_theta (mK_pos k) (LK_pos k) hLm hroot hϑ hϑ4
  refine ⟨h1, fun hk => ?_, fun hk => h2 (by unfold LK mK; split_ifs <;> omega)⟩
  subst hk
  -- for `k = 0` the root is exactly `(log₃ ϑ)/3`, since `L_0 = 4 m_0`
  have hϑ0 : 0 < ϑ := by linarith
  have hsum : ϑ⁻¹ + ϑ ^ (-(4 : ℝ)) = 1 := by
    rw [Real.rpow_neg hϑ0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp; linarith
  have hd0 : rootFn (mK 0) (LK 0) (Real.logb 3 ϑ / mK 0) = 1 := by
    rw [← hsum]
    show rootFn 3 12 (Real.logb 3 ϑ / (3 : ℕ)) = _
    unfold rootFn
    push_cast
    rw [show (3 : ℝ) * (Real.logb 3 ϑ / 3) = Real.logb 3 ϑ by ring,
      show -((12 : ℝ) * (Real.logb 3 ϑ / 3)) = Real.logb 3 ϑ * (-4) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hϑ0,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hϑ0]
  exact (rootFn_strictAnti (mK_pos 0) (LK_pos 0)).injective (hroot.trans hd0.symm)

/-! ## Corollary 5.3 -/

lemma three_mul_mem_V_iff {M : ℕ} : 3 * M ∈ V ↔ M ∈ V := by
  constructor
  · rintro ⟨h0, N, hN, hND, hMN⟩
    exact ⟨by omega, N, hN, hND, mem_D_three_mul.1 (by rwa [mul_assoc] at hMN)⟩
  · rintro ⟨h0, N, hN, hND, hMN⟩
    exact ⟨by omega, N, hN, hND, by rw [mul_assoc]; exact mem_D_three_mul.2 hMN⟩

lemma three_mul_mem_Oinf_iff {M : ℕ} (hM : 0 < M) : 3 * M ∈ Oinf ↔ M ∈ Oinf := by
  constructor
  · rintro ⟨-, j, h1, h2⟩
    rcases j with _ | j
    · simp at h1 h2; omega
    · exact ⟨hM, j, by rw [pow_succ] at h1; omega, by rw [pow_succ] at h2; omega⟩
  · rintro ⟨-, j, h1, h2⟩
    exact ⟨by omega, j + 1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

lemma three_mul_mem_F {M : ℕ} (h : M ∈ F) : 3 * M ∈ F := by
  obtain ⟨h0, hV, hO3, hOi⟩ := h
  refine ⟨by omega, fun hv => hV (three_mul_mem_V_iff.1 hv), fun ⟨_, hl⟩ => hO3 ⟨h0, ?_⟩,
    fun ho => hOi ((three_mul_mem_Oinf_iff h0).1 ho)⟩
  rwa [low3_three_mul h0] at hl

lemma three_mul_mem_H {M : ℕ} (h : M ∈ Hset) : 3 * M ∈ Hset :=
  ⟨by have := h.1; omega, by rw [C1_three_mul]; exact h.2⟩

/-- **Corollary 5.3.** The multipliers `3^r M_k`, `r, k ≥ 0`, all lie in `ℱ ∩ (ℋ ∖ 𝒱)`,
and they are pairwise distinct. -/
theorem pow_mul_Mk_mem (r k : ℕ) : 3 ^ r * Mk k ∈ F ∧ 3 ^ r * Mk k ∈ Hset ∧ 3 ^ r * Mk k ∉ V := by
  induction r with
  | zero => simpa using ⟨Mk_mem_F k, (Mk_mem_H_diff_V k).1, (Mk_mem_H_diff_V k).2⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pow_succ', mul_assoc]
    exact ⟨three_mul_mem_F h1, three_mul_mem_H h2, fun h => h3 (three_mul_mem_V_iff.1 h)⟩

lemma pow_mul_Mk_injective : Function.Injective (fun p : ℕ × ℕ => 3 ^ p.1 * Mk p.2) := by
  rintro ⟨r, k⟩ ⟨r', k'⟩ h
  simp only at h
  have hk : ¬ 3 ∣ Mk k := fun h' => by have := Mk_mod_three k; omega
  have hk' : ¬ 3 ∣ Mk k' := fun h' => by have := Mk_mod_three k'; omega
  -- compare the `3`-adic valuations
  have hr : r = r' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [show r + t + 1 = r + (t + 1) by ring, pow_add, mul_assoc] at h
      have := Nat.eq_of_mul_eq_mul_left (by positivity) h
      exact hk ⟨3 ^ t * Mk k', by rw [this, pow_succ]; ring⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [show r' + t + 1 = r' + (t + 1) by ring, pow_add, mul_assoc] at h
      have := Nat.eq_of_mul_eq_mul_left (by positivity) h
      exact hk' ⟨3 ^ t * Mk k, by rw [← this, pow_succ]; ring⟩
  subst hr
  have := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rw [Mk_strictMono.injective this]

end TernaryQuotients
