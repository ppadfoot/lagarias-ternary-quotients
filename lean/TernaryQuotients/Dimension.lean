/-
# Return-word systems in `ℤ₃` and their Hausdorff dimension

This file develops the dimension argument of Section 5.4 of the paper in a general form.
A *two-word return system* for a multiplier `M` consists of a carry `c`, an entry word `E`
reaching `c` from carry `0`, and two return words `A, B` (lengths `m, L`) leading `c` back to
itself, all with digits `0, 1` and with different first digits. Prepending `E` to all infinite
concatenations of `A` and `B` gives a compact subset of
`C(1,M) = {x ∈ Σ : Mx ∈ Σ} ⊂ ℤ₃` of Hausdorff dimension exactly `d`, where
`3^{-md} + 3^{-Ld} = 1`.

The upper bound uses the coverings by address cylinders; the lower bound uses a Hölder
surjection of exponent `d` onto `[0,1]`, which is equivalent to the mass distribution principle
used in the paper.
-/
import TernaryQuotients.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace TernaryQuotients

open PadicInt Finset Filter Topology

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ## The `3`-adic Cantor set `Σ` and `C(1, M)` -/

/-- `Σ = {Σ_j a_j 3^j : a_j ∈ {0,1}} ⊂ ℤ₃`: every residue modulo `3^n` has digits `0, 1`. -/
def Sigma3 : Set ℤ_[3] := {x | ∀ n, (toZModPow n x).val ∈ D}

/-- `C(1, M) = {x ∈ Σ : M x ∈ Σ}`. -/
def C1 (M : ℕ) : Set ℤ_[3] := {x | x ∈ Sigma3 ∧ (M : ℤ_[3]) * x ∈ Sigma3}

/-- `ℋ = {M ∈ ℕ : dim_H C(1, M) > 0}` (Lagarias, Problem 1.11). -/
def Hset : Set ℕ := {M | 0 < M ∧ 0 < dimH (C1 M)}

lemma three_cast : ((3 : ℕ) : ℤ_[3]) = 3 := by norm_num

lemma toZModPow_val_of_dvd {x : ℤ_[3]} {s N ℓ : ℕ} (hN : N ≤ ℓ) (h : (3 : ℤ_[3]) ^ ℓ ∣ x - s) :
    (toZModPow N x).val = s % 3 ^ N := by
  have h' : x - s ∈ RingHom.ker (toZModPow (p := 3) N) := by
    rw [ker_toZModPow, Ideal.mem_span_singleton, three_cast]
    exact (pow_dvd_pow 3 hN).trans h
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h'
  rw [h', map_natCast, ZMod.val_natCast]

/-- A point that agrees modulo arbitrarily high powers of `3` with members of `𝒟` lies in `Σ`. -/
lemma mem_Sigma3_of_approx {x : ℤ_[3]}
    (h : ∀ N, ∃ s ℓ : ℕ, s ∈ D ∧ N ≤ ℓ ∧ (3 : ℤ_[3]) ^ ℓ ∣ x - s) : x ∈ Sigma3 := by
  intro N
  obtain ⟨s, ℓ, hs, hN, hd⟩ := h N
  rw [toZModPow_val_of_dvd hN hd]
  exact mod_pow_mem_D N hs

lemma toZModPow_three_mul (y : ℤ_[3]) (n : ℕ) :
    (toZModPow (n + 1) (3 * y)).val = 3 * (toZModPow n y).val := by
  set a := (toZModPow n y).val with ha
  have hlt : a < 3 ^ n := by rw [ha]; exact ZMod.val_lt _
  have hy : y - a ∈ RingHom.ker (toZModPow (p := 3) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ha, ZMod.natCast_zmod_val, sub_self]
  rw [ker_toZModPow, Ideal.mem_span_singleton, three_cast] at hy
  have : (3 : ℤ_[3]) ^ (n + 1) ∣ 3 * y - ((3 * a : ℕ) : ℤ_[3]) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, ← mul_sub]
    exact mul_dvd_mul_left 3 hy
  rw [toZModPow_val_of_dvd le_rfl this, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]

/-- `3y ∈ Σ ↔ y ∈ Σ`: shifting digits. -/
lemma three_mul_mem_Sigma3 {y : ℤ_[3]} : 3 * y ∈ Sigma3 ↔ y ∈ Sigma3 := by
  constructor
  · intro h n
    have := h (n + 1)
    rw [toZModPow_three_mul] at this
    exact mem_D_three_mul.1 this
  · intro h n
    rcases n with _ | n
    · have h1 : (toZModPow 0 (3 * y)).val < 1 :=
        (ZMod.val_lt (toZModPow (p := 3) 0 (3 * y))).trans_eq (pow_zero 3)
      rw [show (toZModPow 0 (3 * y)).val = 0 by omega]; exact zero_mem_D
    · rw [toZModPow_three_mul]; exact mem_D_three_mul.2 (h n)

/-- Multiplying the multiplier by `3` does not change `C(1, M)`. -/
lemma C1_three_mul (M : ℕ) : C1 (3 * M) = C1 M := by
  ext x
  simp only [C1, Set.mem_setOf_eq, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, three_mul_mem_Sigma3]

/-! ## Lemma 5.2: an integer identity certifies a path -/

/-- **Lemma 5.2.** If `M [w] + c = [v] + 3^ℓ d` for words `w, v` of length `ℓ` (i.e. naturals
below `3^ℓ`), then digitwise multiplication gives an admissible path from carry `c` to carry `d`
with input `w` and output `v`: there are nonnegative integer carries `c_j` with `c_0 = c`,
`c_ℓ = d` and `M w_j + c_j = v_j + 3 c_{j+1}` (formula (5.1)). -/
theorem path_of_identity (M c d ℓ w v : ℕ) (hw : w < 3 ^ ℓ) (hv : v < 3 ^ ℓ)
    (h : M * w + c = v + 3 ^ ℓ * d) :
    ∃ car : ℕ → ℤ, car 0 = c ∧ car ℓ = d ∧ (∀ j, 0 ≤ car j) ∧
      ∀ j < ℓ, (M : ℤ) * tdig w j + car j = tdig v j + 3 * car (j + 1) := by
  -- `c_j = ⌊v/3^j⌋ + 3^{ℓ-j} d - M ⌊w/3^j⌋` for `j ≤ ℓ`, and `d` afterwards
  set car : ℕ → ℤ := fun j => if j ≤ ℓ then
      ((v / 3 ^ j : ℕ) : ℤ) + 3 ^ (ℓ - j) * d - M * ((w / 3 ^ j : ℕ) : ℤ) else d with hcar
  have key : ∀ j, j ≤ ℓ → (M : ℤ) * ((w % 3 ^ j : ℕ) : ℤ) + c =
      ((v % 3 ^ j : ℕ) : ℤ) + 3 ^ j * car j := by
    intro j hj
    have e1 := Nat.mod_add_div w (3 ^ j)
    have e2 := Nat.mod_add_div v (3 ^ j)
    have hz : ((M * w + c : ℕ) : ℤ) = ((v + 3 ^ ℓ * d : ℕ) : ℤ) := by rw [h]
    simp only [hcar, if_pos hj]
    have hp : (3 : ℤ) ^ ℓ = 3 ^ j * 3 ^ (ℓ - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    push_cast at hz
    have e1' : ((w % 3 ^ j : ℕ) : ℤ) + 3 ^ j * ((w / 3 ^ j : ℕ) : ℤ) = w := by exact_mod_cast e1
    have e2' : ((v % 3 ^ j : ℕ) : ℤ) + 3 ^ j * ((v / 3 ^ j : ℕ) : ℤ) = v := by exact_mod_cast e2
    rw [hp] at hz
    linear_combination hz + (M : ℤ) * e1' - e2'
  have hz0 : (M : ℤ) * w + c = v + 3 ^ ℓ * d := by exact_mod_cast h
  refine ⟨car, ?_, ?_, fun j => ?_, fun j hj => ?_⟩
  · simp only [hcar, Nat.zero_le, if_true, pow_zero, Nat.div_one, Nat.sub_zero]
    linarith
  · simp only [hcar, le_refl, if_true, Nat.sub_self, pow_zero, Nat.div_eq_of_lt hv,
      Nat.div_eq_of_lt hw]
    push_cast; ring
  · by_cases hj : j ≤ ℓ
    · -- `3^j c_j = M (w mod 3^j) + c - (v mod 3^j) > -3^j`
      have := key j hj
      have hlt : ((v % 3 ^ j : ℕ) : ℤ) < 3 ^ j := by exact_mod_cast Nat.mod_lt v (by positivity)
      have hpos : (0 : ℤ) ≤ (M : ℤ) * ((w % 3 ^ j : ℕ) : ℤ) + c := by positivity
      have h3 : (0 : ℤ) < 3 ^ j := by positivity
      by_contra hneg; push_neg at hneg
      have : 3 ^ j * car j ≤ -(3 ^ j) := by nlinarith
      linarith
    · simp [hcar, hj]
  · have k1 := key j hj.le
    have k2 := key (j + 1) hj
    have m1 : ((w % 3 ^ (j + 1) : ℕ) : ℤ) = ((w % 3 ^ j : ℕ) : ℤ) + 3 ^ j * tdig w j := by
      have := Nat.mod_pow_succ (b := 3) (x := w) (k := j)
      push_cast [this, tdig]; ring
    have m2 : ((v % 3 ^ (j + 1) : ℕ) : ℤ) = ((v % 3 ^ j : ℕ) : ℤ) + 3 ^ j * tdig v j := by
      have := Nat.mod_pow_succ (b := 3) (x := v) (k := j)
      push_cast [this, tdig]; ring
    rw [m1, m2, pow_succ] at k2
    have h3 : (0 : ℤ) < 3 ^ j := by positivity
    have : (3 : ℤ) ^ j * ((M : ℤ) * tdig w j + car j) = 3 ^ j * (tdig v j + 3 * car (j + 1)) := by
      linear_combination k2 - k1
    exact mul_left_cancel₀ h3.ne' this

/-! ## Two-word return systems -/

/-- A two-word return system for multiplication by `M` (Lemma 5.2 and Section 5.4): an entry
word `E ↦ E_out` from carry `0` to carry `c`, and two return words `A ↦ A_out`, `B ↦ B_out`
from `c` to `c`, all with digits `0, 1`, whose first digits differ. -/
structure TwoWord (M : ℕ) where
  c : ℕ
  E : ℕ
  Eo : ℕ
  e : ℕ
  A : ℕ
  Ao : ℕ
  m : ℕ
  B : ℕ
  Bo : ℕ
  L : ℕ
  hE : M * E = Eo + 3 ^ e * c
  hA : M * A + c = Ao + 3 ^ m * c
  hB : M * B + c = Bo + 3 ^ L * c
  hED : E ∈ D
  hEoD : Eo ∈ D
  hAD : A ∈ D
  hAoD : Ao ∈ D
  hBD : B ∈ D
  hBoD : Bo ∈ D
  hElt : E < 3 ^ e
  hEolt : Eo < 3 ^ e
  hAlt : A < 3 ^ m
  hAolt : Ao < 3 ^ m
  hBlt : B < 3 ^ L
  hBolt : Bo < 3 ^ L
  hm : 1 ≤ m
  hL : 1 ≤ L
  hdig : A % 3 ≠ B % 3

namespace TwoWord

variable {M : ℕ} (W : TwoWord M)

/-! ### Words and their concatenations -/

/-- Length of block `b` (`false ↦ A`, `true ↦ B`). -/
def len (b : Bool) : ℕ := if b then W.L else W.m
/-- Input value of block `b`. -/
def val (b : Bool) : ℕ := if b then W.B else W.A
/-- Output value of block `b`. -/
def out (b : Bool) : ℕ := if b then W.Bo else W.Ao

lemma one_le_len (b : Bool) : 1 ≤ W.len b := by cases b <;> simp [len, W.hm, W.hL]

lemma val_lt (b : Bool) : W.val b < 3 ^ W.len b := by cases b <;> simp [val, len, W.hAlt, W.hBlt]
lemma out_lt (b : Bool) : W.out b < 3 ^ W.len b := by cases b <;> simp [out, len, W.hAolt, W.hBolt]
lemma val_mem (b : Bool) : W.val b ∈ D := by cases b <;> simp [val, W.hAD, W.hBD]
lemma out_mem (b : Bool) : W.out b ∈ D := by cases b <;> simp [out, W.hAoD, W.hBoD]
lemma block (b : Bool) : M * W.val b + W.c = W.out b + 3 ^ W.len b * W.c := by
  cases b <;> simp [val, out, len, W.hA, W.hB]

/-- Shift of an address by `n` blocks. -/
def sh (n : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i => ω (i + n)

/-- Total length of the first `n` blocks. -/
def pos (ω : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, W.len (ω i)

@[simp] lemma sh_zero (ω : ℕ → Bool) : sh 0 ω = ω := by funext i; simp [sh]

lemma pos_succ (ω : ℕ → Bool) (n : ℕ) : W.pos ω (n + 1) = W.pos ω n + W.len (ω n) :=
  sum_range_succ _ _

lemma pos_succ' (ω : ℕ → Bool) (n : ℕ) : W.pos ω (n + 1) = W.len (ω 0) + W.pos (sh 1 ω) n := by
  rw [pos, sum_range_succ', add_comm]; rfl

lemma le_pos (ω : ℕ → Bool) (n : ℕ) : n ≤ W.pos ω n := by
  induction n with
  | zero => simp [pos]
  | succ n ih => rw [pos_succ]; have := W.one_le_len (ω n); omega

lemma pos_add (ω : ℕ → Bool) (n k : ℕ) : W.pos ω (n + k) = W.pos ω n + W.pos (sh n ω) k := by
  rw [pos, pos, pos, sum_range_add]; simp [sh, add_comm]

/-- The (natural-number) value of the concatenation of the first `n` blocks, for a word map. -/
def concat (f : Bool → ℕ) (ω : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, 3 ^ W.pos ω i * f (ω i)

lemma concat_succ (f : Bool → ℕ) (ω : ℕ → Bool) (n : ℕ) :
    W.concat f ω (n + 1) = W.concat f ω n + 3 ^ W.pos ω n * f (ω n) := sum_range_succ _ _

lemma concat_lt_mem (f : Bool → ℕ) (hf : ∀ b, f b < 3 ^ W.len b) (hD : ∀ b, f b ∈ D)
    (ω : ℕ → Bool) (n : ℕ) : W.concat f ω n < 3 ^ W.pos ω n ∧ W.concat f ω n ∈ D := by
  induction n with
  | zero => simp [concat, pos, zero_mem_D]
  | succ n ih =>
    rw [concat_succ, pos_succ, pow_add]
    refine ⟨?_, concat_mem_D _ ih.2 ih.1 (hD _)⟩
    have := hf (ω n)
    have : 3 ^ W.pos ω n * f (ω n) + 3 ^ W.pos ω n ≤ 3 ^ W.pos ω n * 3 ^ W.len (ω n) := by
      nlinarith
    omega

/-! ### The series in `ℤ₃` -/

lemma norm_three_pow (k : ℕ) : ‖(3 : ℤ_[3]) ^ k‖ = (3 : ℝ)⁻¹ ^ k := by
  rw [norm_pow, show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) by norm_num, norm_p]; simp

lemma norm_term_le (f : Bool → ℕ) (ω : ℕ → Bool) (i : ℕ) :
    ‖(3 : ℤ_[3]) ^ W.pos ω i * (f (ω i) : ℤ_[3])‖ ≤ (3 : ℝ)⁻¹ ^ i := by
  rw [norm_mul, norm_three_pow]
  calc (3 : ℝ)⁻¹ ^ W.pos ω i * ‖(f (ω i) : ℤ_[3])‖ ≤ (3 : ℝ)⁻¹ ^ W.pos ω i * 1 :=
        mul_le_mul_of_nonneg_left (norm_le_one _) (by positivity)
    _ ≤ (3 : ℝ)⁻¹ ^ i := by
        rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (W.le_pos ω i)

lemma summable_term (f : Bool → ℕ) (ω : ℕ → Bool) :
    Summable (fun i => (3 : ℤ_[3]) ^ W.pos ω i * (f (ω i) : ℤ_[3])) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (W.norm_term_le f ω)

/-- The `3`-adic value of the infinite concatenation of the blocks of `ω`. -/
noncomputable def ser (f : Bool → ℕ) (ω : ℕ → Bool) : ℤ_[3] :=
  ∑' i, (3 : ℤ_[3]) ^ W.pos ω i * (f (ω i) : ℤ_[3])

lemma ser_shift (f : Bool → ℕ) (ω : ℕ → Bool) :
    W.ser f ω = f (ω 0) + 3 ^ W.len (ω 0) * W.ser f (sh 1 ω) := by
  rw [ser, (W.summable_term f ω).tsum_eq_zero_add, ser,
    ← (W.summable_term f (sh 1 ω)).tsum_mul_left]
  congr 1
  · simp [pos]
  · refine tsum_congr (fun i => ?_)
    rw [pos_succ', pow_add, mul_assoc]; rfl

lemma sh_sh (n : ℕ) (ω : ℕ → Bool) : sh 1 (sh n ω) = sh (n + 1) ω := by
  funext i; simp only [sh]; congr 1; ring

lemma ser_iter (f : Bool → ℕ) (ω : ℕ → Bool) (n : ℕ) :
    W.ser f ω = W.concat f ω n + 3 ^ W.pos ω n * W.ser f (sh n ω) := by
  induction n with
  | zero => simp [concat, pos, sh]
  | succ n ih =>
    rw [ih, W.ser_shift f (sh n ω), sh_sh, concat_succ, pos_succ]
    simp only [sh, zero_add]
    push_cast; ring

lemma ser_mem (f : Bool → ℕ) (hf : ∀ b, f b < 3 ^ W.len b) (hD : ∀ b, f b ∈ D)
    (Epre e : ℕ) (hE : Epre ∈ D) (hElt : Epre < 3 ^ e) (ω : ℕ → Bool) :
    (Epre : ℤ_[3]) + 3 ^ e * W.ser f ω ∈ Sigma3 := by
  apply mem_Sigma3_of_approx
  intro N
  obtain ⟨h1, h2⟩ := W.concat_lt_mem f hf hD ω N
  refine ⟨Epre + 3 ^ e * W.concat f ω N, e + W.pos ω N, concat_mem_D e hE hElt h2,
    by have := W.le_pos ω N; omega, ?_⟩
  rw [W.ser_iter f ω N]
  push_cast
  exact ⟨W.ser f (sh N ω), by ring⟩

/-- The point of `ℤ₃` with address `ω`: the entry word followed by the blocks. -/
noncomputable def Φ (ω : ℕ → Bool) : ℤ_[3] := (W.E : ℤ_[3]) + 3 ^ W.e * W.ser W.val ω

/-- Telescoping (5.1) through infinitely many blocks: `M T + c = O`. -/
lemma mul_ser (ω : ℕ → Bool) : (M : ℤ_[3]) * W.ser W.val ω + W.c = W.ser W.out ω := by
  set Δ : (ℕ → Bool) → ℤ_[3] := fun ω => (M : ℤ_[3]) * W.ser W.val ω + W.c - W.ser W.out ω
  have hstep : ∀ ω, Δ ω = 3 ^ W.len (ω 0) * Δ (sh 1 ω) := by
    intro ω
    simp only [Δ]
    rw [W.ser_shift W.val ω, W.ser_shift W.out ω]
    have hb : ((M * W.val (ω 0) + W.c : ℕ) : ℤ_[3]) = ((W.out (ω 0) + 3 ^ W.len (ω 0) * W.c : ℕ) : ℤ_[3]) := by
      rw [W.block]
    push_cast at hb
    linear_combination hb
  have hiter : ∀ n ω, Δ ω = 3 ^ W.pos ω n * Δ (sh n ω) := by
    intro n
    induction n with
    | zero => intro ω; simp [pos, sh]
    | succ n ih =>
      intro ω
      rw [ih ω, hstep (sh n ω), sh_sh, pos_succ]
      simp only [sh, zero_add]; ring
  have hsmall : ∀ n, ‖Δ ω‖ ≤ (3 : ℝ)⁻¹ ^ n := by
    intro n
    rw [hiter n ω, norm_mul, norm_three_pow]
    calc (3 : ℝ)⁻¹ ^ W.pos ω n * ‖Δ (sh n ω)‖ ≤ (3 : ℝ)⁻¹ ^ W.pos ω n * 1 :=
          mul_le_mul_of_nonneg_left (norm_le_one _) (by positivity)
      _ ≤ (3 : ℝ)⁻¹ ^ n := by
          rw [mul_one]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (W.le_pos ω n)
  have : Δ ω = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 : ℝ)⁻¹ < 1)) hsmall) (norm_nonneg _)
  simpa [Δ, sub_eq_zero] using this

lemma Φ_mem (ω : ℕ → Bool) : W.Φ ω ∈ C1 M := by
  refine ⟨W.ser_mem W.val W.val_lt W.val_mem W.E W.e W.hED W.hElt ω, ?_⟩
  have : (M : ℤ_[3]) * W.Φ ω = (W.Eo : ℤ_[3]) + 3 ^ W.e * W.ser W.out ω := by
    rw [Φ, ← W.mul_ser ω]
    have h := congrArg (fun n : ℕ => (n : ℤ_[3])) W.hE
    push_cast at h
    linear_combination h
  rw [this]
  exact W.ser_mem W.out W.out_lt W.out_mem W.Eo W.e W.hEoD W.hEolt ω

/-! ### Distances -/

lemma ser_mod_three (f : Bool → ℕ) (ω : ℕ → Bool) :
    ∃ y : ℤ_[3], W.ser f ω = f (ω 0) + 3 * y := by
  rw [W.ser_shift f ω]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (W.one_le_len (ω 0))
  exact ⟨3 ^ k * W.ser f (sh 1 ω), by rw [hk, pow_succ]; ring⟩

lemma norm_ser_sub_of_ne {ω ω' : ℕ → Bool} (h : ω 0 ≠ ω' 0) :
    ‖W.ser W.val ω - W.ser W.val ω'‖ = 1 := by
  obtain ⟨y, hy⟩ := W.ser_mod_three W.val ω
  obtain ⟨y', hy'⟩ := W.ser_mod_three W.val ω'
  refine le_antisymm (norm_le_one _) (not_lt.1 fun hlt => ?_)
  rw [norm_lt_one_iff_dvd, three_cast, hy, hy'] at hlt
  set z : ℤ := (W.val (ω 0) : ℤ) - W.val (ω' 0)
  have hz : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ ((z : ℤ) : ℤ_[3]) := by
    rw [three_cast, pow_one]
    have e : ((z : ℤ) : ℤ_[3]) = (↑(W.val (ω 0)) + 3 * y - (↑(W.val (ω' 0)) + 3 * y')) - 3 * (y - y') := by
      simp only [z]; push_cast; ring
    rw [e]; exact dvd_sub hlt (dvd_mul_right _ _)
  have h3 := (pow_p_dvd_int_iff 1 z).1 hz
  simp only [pow_one, Nat.cast_ofNat] at h3
  apply W.hdig
  cases hω : ω 0 <;> cases hω' : ω' 0 <;> simp_all [val, z] <;> omega

/-- Two addresses that agree on the first `n` blocks. -/
lemma agree_pos {ω ω' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    W.pos ω n = W.pos ω' n := sum_congr rfl (fun i hi => by rw [h i (mem_range.1 hi)])

lemma agree_concat (f : Bool → ℕ) {ω ω' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    W.concat f ω n = W.concat f ω' n := by
  refine sum_congr rfl (fun i hi => ?_)
  have hi := mem_range.1 hi
  rw [W.agree_pos (fun j hj => h j (by omega)), h i hi]

lemma Φ_sub (ω ω' : ℕ → Bool) {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    W.Φ ω - W.Φ ω' = 3 ^ (W.e + W.pos ω n) * (W.ser W.val (sh n ω) - W.ser W.val (sh n ω')) := by
  rw [Φ, Φ, W.ser_iter W.val ω n, W.ser_iter W.val ω' n, W.agree_concat W.val h,
    W.agree_pos h, pow_add]
  ring

lemma norm_Φ_sub_le (ω ω' : ℕ → Bool) {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    ‖W.Φ ω - W.Φ ω'‖ ≤ (3 : ℝ)⁻¹ ^ (W.e + W.pos ω n) := by
  rw [W.Φ_sub ω ω' h, norm_mul, norm_three_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_le_one _)

lemma norm_Φ_sub_eq (ω ω' : ℕ → Bool) {n : ℕ} (h : ∀ i < n, ω i = ω' i) (hn : ω n ≠ ω' n) :
    ‖W.Φ ω - W.Φ ω'‖ = (3 : ℝ)⁻¹ ^ (W.e + W.pos ω n) := by
  rw [W.Φ_sub ω ω' h, norm_mul, norm_three_pow, W.norm_ser_sub_of_ne (by simpa [sh] using hn),
    mul_one]

lemma Φ_injective : Function.Injective W.Φ := by
  intro ω ω' heq
  by_contra hne
  have hex : ∃ i, ω i ≠ ω' i := by by_contra h; push_neg at h; exact hne (funext h)
  classical
  set n := Nat.find hex
  have h1 : ∀ i < n, ω i = ω' i := fun i hi => by
    by_contra h; exact Nat.find_min hex hi h
  have := W.norm_Φ_sub_eq ω ω' h1 (Nat.find_spec hex)
  rw [heq, sub_self, norm_zero] at this
  exact absurd this.symm (by positivity)

lemma Φ_continuous : Continuous W.Φ := by
  refine continuous_iff_continuousAt.2 (fun ω => ?_)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
  -- the cylinder of length `n` around `ω` is a neighbourhood in the product topology
  have hnhds : ∀ᶠ ω' in 𝓝 ω, ∀ i ∈ range n, ω' i = ω i := by
    rw [eventually_all_finset]
    intro i _
    exact ((continuous_apply i).continuousAt.eventually_mem
      ((isOpen_discrete {ω i}).mem_nhds (Set.mem_singleton _))).mono (fun _ h => h)
  refine hnhds.mono (fun ω' h => ?_)
  rw [dist_eq_norm]
  calc ‖W.Φ ω' - W.Φ ω‖ ≤ (3 : ℝ)⁻¹ ^ (W.e + W.pos ω' n) :=
        W.norm_Φ_sub_le ω' ω (fun i hi => h i (mem_range.2 hi))
    _ ≤ (3 : ℝ)⁻¹ ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by have := W.le_pos ω' n; omega)
    _ < ε := hn

/-! ### A Hölder surjection onto `[0,1]` -/

section Psi

variable (d : ℝ)

/-- The weight `3^{-d·len(b)}` of a block. -/
noncomputable def wt (b : Bool) : ℝ := (3 : ℝ) ^ (-(d * W.len b))

/-- `∏_{i<n} wt(ω i)`, the length of the address interval of the first `n` blocks. -/
noncomputable def prodW (ω : ℕ → Bool) (n : ℕ) : ℝ := ∏ i ∈ range n, W.wt d (ω i)

lemma wt_pos (b : Bool) : 0 < W.wt d b := Real.rpow_pos_of_pos (by norm_num) _

lemma prodW_succ (ω : ℕ → Bool) (n : ℕ) : W.prodW d ω (n + 1) = W.prodW d ω n * W.wt d (ω n) :=
  prod_range_succ _ _

lemma prodW_pos (ω : ℕ → Bool) (n : ℕ) : 0 < W.prodW d ω n :=
  prod_pos (fun i _ => W.wt_pos d _)

lemma prodW_eq (ω : ℕ → Bool) (n : ℕ) : W.prodW d ω n = (3 : ℝ) ^ (-(d * W.pos ω n)) := by
  induction n with
  | zero => simp [prodW, pos]
  | succ n ih =>
    rw [prodW_succ, ih, pos_succ, wt, ← Real.rpow_add (by norm_num)]
    push_cast; ring_nf

lemma prodW_add (ω : ℕ → Bool) (n i : ℕ) :
    W.prodW d ω (n + i) = W.prodW d ω n * W.prodW d (sh n ω) i := by
  rw [prodW, prod_range_add, prodW, prodW]
  congr 1
  refine prod_congr rfl (fun j _ => ?_)
  simp only [sh, add_comm]

/-- The terms of the coding map `ψ`. -/
noncomputable def psiTerm (ω : ℕ → Bool) (i : ℕ) : ℝ :=
  (if ω i then W.wt d false else 0) * W.prodW d ω i

/-- The coding map `ψ` from addresses to `[0,1]`: block `A` chooses the left subinterval of
relative length `3^{-md}` and block `B` the right one of relative length `3^{-Ld}`. -/
noncomputable def psi (ω : ℕ → Bool) : ℝ := ∑' i, W.psiTerm d ω i

lemma psiTerm_nonneg (ω : ℕ → Bool) (i : ℕ) : 0 ≤ W.psiTerm d ω i :=
  mul_nonneg (by split_ifs; exacts [(W.wt_pos d _).le, le_rfl]) (W.prodW_pos d ω i).le

lemma psiTerm_shift (ω : ℕ → Bool) (n i : ℕ) :
    W.psiTerm d ω (i + n) = W.prodW d ω n * W.psiTerm d (sh n ω) i := by
  unfold psiTerm
  rw [add_comm i n, prodW_add]; simp only [sh, add_comm i n]; ring

/-- The greedy orbit used to show that `ψ` is onto `[0,1]`. -/
noncomputable def orbit (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => if W.wt d false < orbit y n then (orbit y n - W.wt d false) / W.wt d true
      else orbit y n / W.wt d false

/-- The address produced by the greedy orbit. -/
noncomputable def addr (y : ℝ) (n : ℕ) : Bool := decide (W.wt d false < W.orbit d y n)

/-- The common ratio bound `q = max(wt A, wt B)`. -/
noncomputable def qmax : ℝ := max (W.wt d false) (W.wt d true)

lemma wt_le_qmax (b : Bool) : W.wt d b ≤ W.qmax d := by
  cases b; exacts [le_max_left _ _, le_max_right _ _]

lemma qmax_nonneg : 0 ≤ W.qmax d := le_trans (W.wt_pos d false).le (le_max_left _ _)

lemma prodW_le (ω : ℕ → Bool) (n : ℕ) : W.prodW d ω n ≤ W.qmax d ^ n := by
  calc W.prodW d ω n ≤ ∏ i ∈ range n, W.qmax d :=
        prod_le_prod₀ (fun i _ => (W.wt_pos d _).le) (fun i _ => W.wt_le_qmax d _)
    _ = W.qmax d ^ n := by rw [prod_const, card_range]

variable {d} (hd : 0 < d) (hsum : W.wt d false + W.wt d true = 1)
include hd

lemma wt_lt_one (b : Bool) : W.wt d b < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
  have := W.one_le_len b
  have : (1 : ℝ) ≤ W.len b := by exact_mod_cast this
  nlinarith

lemma qmax_lt_one : W.qmax d < 1 := max_lt (W.wt_lt_one hd false) (W.wt_lt_one hd true)

lemma psiTerm_le (ω : ℕ → Bool) (i : ℕ) : W.psiTerm d ω i ≤ W.qmax d ^ i := by
  unfold psiTerm
  calc (if ω i then W.wt d false else 0) * W.prodW d ω i ≤ 1 * W.prodW d ω i := by
        refine mul_le_mul_of_nonneg_right ?_ (W.prodW_pos d ω i).le
        split_ifs; exacts [(W.wt_lt_one hd _).le, zero_le_one]
    _ ≤ _ := by rw [one_mul]; exact W.prodW_le d ω i

lemma summable_psiTerm (ω : ℕ → Bool) : Summable (W.psiTerm d ω) :=
  Summable.of_nonneg_of_le (W.psiTerm_nonneg d ω) (W.psiTerm_le hd ω)
    (summable_geometric_of_lt_one (W.qmax_nonneg d) (W.qmax_lt_one hd))

include hsum in
lemma partial_le (ω : ℕ → Bool) (n : ℕ) :
    ∑ i ∈ range n, W.psiTerm d ω i + W.prodW d ω n ≤ 1 := by
  induction n with
  | zero => simp [prodW]
  | succ n ih =>
    rw [sum_range_succ, prodW_succ]
    have hp := W.prodW_pos d ω n
    have ht : W.psiTerm d ω n = (if ω n then W.wt d false else 0) * W.prodW d ω n := rfl
    have hwf := W.wt_lt_one hd false
    rw [ht]
    cases h : ω n
    · simp only [Bool.false_eq_true, if_false, zero_mul, add_zero]
      have : W.prodW d ω n * W.wt d false ≤ W.prodW d ω n :=
        mul_le_of_le_one_right hp.le hwf.le
      linarith
    · simp only [if_true]
      have : W.wt d false * W.prodW d ω n + W.prodW d ω n * W.wt d true = W.prodW d ω n := by
        rw [mul_comm, ← mul_add, hsum, mul_one]
      linarith

include hsum in
lemma psi_le_one (ω : ℕ → Bool) : W.psi d ω ≤ 1 :=
  Real.tsum_le_of_sum_range_le (W.psiTerm_nonneg d ω)
    (fun n => by have := W.partial_le hd hsum ω n; have := (W.prodW_pos d ω n).le; linarith)

lemma psi_nonneg (ω : ℕ → Bool) : 0 ≤ W.psi d ω := tsum_nonneg (W.psiTerm_nonneg d ω)

lemma psi_iter (ω : ℕ → Bool) (n : ℕ) :
    W.psi d ω = ∑ i ∈ range n, W.psiTerm d ω i + W.prodW d ω n * W.psi d (sh n ω) := by
  rw [psi, ← (W.summable_psiTerm hd ω).sum_add_tsum_nat_add n, psi, ← tsum_mul_left]
  congr 1
  exact tsum_congr (fun i => W.psiTerm_shift d ω n i)

include hsum in
/-- Addresses agreeing on `n` blocks have `ψ`-values within `∏_{i<n} wt(ω i)`. -/
lemma psi_sub_le {ω ω' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    |W.psi d ω - W.psi d ω'| ≤ W.prodW d ω n := by
  have hp : ∀ j ≤ n, W.prodW d ω j = W.prodW d ω' j := fun j hj =>
    prod_congr rfl (fun i hi => by rw [h i (by simp at hi; omega)])
  have hs : ∑ i ∈ range n, W.psiTerm d ω i = ∑ i ∈ range n, W.psiTerm d ω' i := by
    refine sum_congr rfl (fun i hi => ?_)
    have hi := mem_range.1 hi
    unfold psiTerm
    rw [h i hi, hp i hi.le]
  rw [W.psi_iter hd ω n, W.psi_iter hd ω' n, hs, ← hp n le_rfl]
  have h1 := W.psi_nonneg hd (sh n ω); have h2 := W.psi_le_one hd hsum (sh n ω)
  have h3 := W.psi_nonneg hd (sh n ω'); have h4 := W.psi_le_one hd hsum (sh n ω')
  have hpp := W.prodW_pos d ω n
  rw [abs_le]; constructor <;> nlinarith

include hsum in
lemma orbit_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : W.orbit d y n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have ha := W.wt_pos d false; have hb := W.wt_pos d true
    simp only [orbit]
    split_ifs with h
    · constructor
      · exact div_nonneg (by linarith) hb.le
      · rw [div_le_one hb]; linarith
    · push_neg at h
      exact ⟨div_nonneg h0 ha.le, by rw [div_le_one ha]; exact h⟩

include hsum in
lemma orbit_step (y : ℝ) (n : ℕ) :
    W.orbit d y n = (if W.addr d y n then W.wt d false else 0) +
      W.wt d (W.addr d y n) * W.orbit d y (n + 1) := by
  have ha := W.wt_pos d false; have hb := W.wt_pos d true
  simp only [addr, orbit]
  by_cases h : W.wt d false < W.orbit d y n
  · simp only [h, decide_true, if_true]; field_simp; linarith
  · simp only [h, decide_false, if_false, Bool.false_eq_true, zero_add]; field_simp

include hsum in
lemma orbit_partial (y : ℝ) (n : ℕ) :
    y = ∑ i ∈ range n, W.psiTerm d (W.addr d y) i + W.prodW d (W.addr d y) n * W.orbit d y n := by
  induction n with
  | zero => simp [prodW, orbit]
  | succ n ih =>
    have hs := W.orbit_step hd hsum y n
    have ht : W.psiTerm d (W.addr d y) n =
        (if W.addr d y n then W.wt d false else 0) * W.prodW d (W.addr d y) n := rfl
    rw [sum_range_succ, prodW_succ, ht]
    calc y = ∑ i ∈ range n, W.psiTerm d (W.addr d y) i +
          W.prodW d (W.addr d y) n * W.orbit d y n := ih
      _ = _ := by rw [hs]; ring

include hsum in
/-- `ψ` maps the addresses onto `[0,1]`. -/
lemma psi_surj {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : W.psi d (W.addr d y) = y := by
  set ω := W.addr d y
  have key : ∀ n, |W.psi d ω - y| ≤ W.qmax d ^ n := by
    intro n
    rw [W.psi_iter hd ω n]
    conv_lhs => rw [W.orbit_partial hd hsum y n]
    have h1 := W.psi_nonneg hd (sh n ω); have h2 := W.psi_le_one hd hsum (sh n ω)
    obtain ⟨h3, h4⟩ := W.orbit_mem hd hsum hy n
    have hp := W.prodW_pos d ω n; have hq := W.prodW_le d ω n
    rw [abs_le]; constructor <;> nlinarith
  have : |W.psi d ω - y| = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (W.qmax_nonneg d)
      (W.qmax_lt_one hd)) key) (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at this
  exact this

end Psi

/-! ### The dimension -/

lemma inv_pow_rpow (P : ℕ) (d : ℝ) : ((3 : ℝ)⁻¹ ^ P) ^ d = (3 : ℝ) ^ (-(d * P)) := by
  rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    Real.rpow_neg (by norm_num), mul_comm]

lemma norm_le_iff_edist {x y : ℤ_[3]} {r : ℝ} (hr : 0 ≤ r) (h : ‖x - y‖ ≤ r) :
    edist x y ≤ ENNReal.ofReal r := by
  rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal h

/-- The upper bound `dim_H ≤ d`, from the coverings by `2^n` address cylinders. -/
lemma dimH_le (d : ℝ) (hd : 0 < d) (hsum : W.wt d false + W.wt d true = 1) :
    dimH (Set.range W.Φ) ≤ ENNReal.ofReal d := by
  obtain ⟨dn, hdnR⟩ : ∃ dn : NNReal, (dn : ℝ) = d := ⟨d.toNNReal, Real.coe_toNNReal d hd.le⟩
  have hdn : ENNReal.ofReal d = (dn : ENNReal) := by rw [← hdnR, ENNReal.ofReal_coe_nnreal]
  rw [hdn]
  borelize ℤ_[3]
  apply dimH_le_of_hausdorffMeasure_ne_top
  -- cylinders indexed by `w : Fin n → Bool`
  set ext : ∀ n, (Fin n → Bool) → ℕ → Bool := fun n w i => if h : i < n then w ⟨i, h⟩ else false
  set t : ∀ n : ℕ, (Fin n → Bool) → Set ℤ_[3] := fun n w =>
    W.Φ '' {ω | ∀ i : Fin n, ω i = w i}
  have hdiam : ∀ n (w : Fin n → Bool),
      Metric.ediam (t n w) ≤ ENNReal.ofReal ((3 : ℝ)⁻¹ ^ W.pos (ext n w) n) := by
    intro n w
    refine Metric.ediam_le (fun x hx y hy => ?_)
    obtain ⟨ω, hω, rfl⟩ := hx
    obtain ⟨ω', hω', rfl⟩ := hy
    have hag : ∀ i < n, ω i = ω' i := fun i hi => by
      rw [hω ⟨i, hi⟩, hω' ⟨i, hi⟩]
    have hag' : ∀ i < n, ω i = ext n w i := fun i hi => by
      rw [hω ⟨i, hi⟩]; simp [ext, hi]
    refine norm_le_iff_edist (by positivity) ((W.norm_Φ_sub_le ω ω' hag).trans ?_)
    rw [W.agree_pos hag']
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (X := ℤ_[3]) (ι := fun n => Fin n → Bool) (d := (dn : ℝ))
    (Set.range W.Φ) (l := atTop) (fun n => ENNReal.ofReal ((3 : ℝ)⁻¹ ^ n))
    (by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    t
    (Eventually.of_forall (fun n w => (hdiam n w).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (W.le_pos _ n)))))
    (Eventually.of_forall (fun n x hx => by
      obtain ⟨ω, rfl⟩ := hx
      exact Set.mem_iUnion.2 ⟨fun i => ω i, ⟨ω, fun i => rfl, rfl⟩⟩))
  -- each covering sum is at most `(wt A + wt B)^n = 1`
  have hsum_le : ∀ n, ∑ w : Fin n → Bool, Metric.ediam (t n w) ^ (dn : ℝ) ≤ 1 := by
    intro n
    have h1 : ∀ w : Fin n → Bool, Metric.ediam (t n w) ^ (dn : ℝ) ≤
        ENNReal.ofReal (∏ i : Fin n, W.wt d (w i)) := by
      intro w
      refine (ENNReal.rpow_le_rpow (hdiam n w) dn.coe_nonneg).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (p := (dn : ℝ)) (by positivity) dn.coe_nonneg]
      congr 1
      rw [hdnR, inv_pow_rpow, ← W.prodW_eq d (ext n w) n, prodW, ← Fin.prod_univ_eq_prod_range]
      refine prod_congr rfl (fun i _ => ?_)
      simp [ext]
    calc ∑ w : Fin n → Bool, Metric.ediam (t n w) ^ (dn : ℝ)
        ≤ ∑ w : Fin n → Bool, ENNReal.ofReal (∏ i : Fin n, W.wt d (w i)) := sum_le_sum (fun w _ => h1 w)
      _ = ENNReal.ofReal (∑ w : Fin n → Bool, ∏ i : Fin n, W.wt d (w i)) :=
          (ENNReal.ofReal_sum_of_nonneg (fun w _ => prod_nonneg (fun i _ => (W.wt_pos d _).le))).symm
      _ = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin n) b => W.wt d b)]
          simp [Fintype.sum_bool, add_comm, hsum]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans ?_)
  calc liminf (fun n => ∑ w : Fin n → Bool, Metric.ediam (t n w) ^ (dn : ℝ)) atTop
      ≤ liminf (fun _ => (1 : ENNReal)) atTop := liminf_le_liminf (Eventually.of_forall hsum_le)
    _ = 1 := liminf_const 1

/-- The lower bound `dim_H ≥ d`, from the Hölder surjection `ψ` onto `[0,1]`. -/
lemma le_dimH (d : ℝ) (hd : 0 < d) (hsum : W.wt d false + W.wt d true = 1) :
    ENNReal.ofReal d ≤ dimH (Set.range W.Φ) := by
  obtain ⟨dn, hdnR⟩ : ∃ dn : NNReal, (dn : ℝ) = d := ⟨d.toNNReal, Real.coe_toNNReal d hd.le⟩
  have hdn : ENNReal.ofReal d = (dn : ENNReal) := by rw [← hdnR, ENNReal.ofReal_coe_nnreal]
  set g : ℤ_[3] → ℝ := fun x => W.psi d (Function.invFun W.Φ x)
  have hg : ∀ ω, g (W.Φ ω) = W.psi d ω := fun ω => by
    simp only [g, Function.leftInverse_invFun W.Φ_injective ω]
  obtain ⟨C, hCR⟩ : ∃ C : NNReal, (C : ℝ) = (3 : ℝ) ^ (d * W.e) :=
    ⟨((3 : ℝ) ^ (d * W.e)).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  have hhold : HolderOnWith C dn g (Set.range W.Φ) := by
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    rw [hg, hg]
    by_cases hω : ω = ω'
    · subst hω; simp
    have hex : ∃ i, ω i ≠ ω' i := by by_contra h; push_neg at h; exact hω (funext h)
    classical
    set n := Nat.find hex
    have h1 : ∀ i < n, ω i = ω' i := fun i hi => by
      by_contra h; exact Nat.find_min hex hi h
    have hdist := W.norm_Φ_sub_eq ω ω' h1 (Nat.find_spec hex)
    have hpsi := W.psi_sub_le hd hsum h1
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, hdist,
      ENNReal.ofReal_rpow_of_nonneg (p := (dn : ℝ)) (by positivity) dn.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hpsi.trans (le_of_eq ?_))
    rw [W.prodW_eq d ω n, hCR, hdnR, inv_pow_rpow, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have himg : Set.Icc (0 : ℝ) 1 ⊆ g '' Set.range W.Φ := by
    intro y hy
    exact ⟨W.Φ (W.addr (d := d) y), ⟨_, rfl⟩, by rw [hg, W.psi_surj hd hsum hy]⟩
  have hI : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num⟩)]
    simp
  have hdnpos : (0 : NNReal) < dn := by rw [← NNReal.coe_pos, hdnR]; exact hd
  have := (dimH_mono himg).trans (hhold.dimH_image_le hdnpos)
  have hdn0 : (dn : ENNReal) ≠ 0 := by
    rw [ENNReal.coe_ne_zero]; intro h
    rw [h, NNReal.coe_zero] at hdnR; linarith
  rw [hI, ENNReal.le_div_iff_mul_le (Or.inl hdn0) (Or.inl ENNReal.coe_ne_top), one_mul] at this
  rw [hdn]; exact this

/-- **Dimension of a two-word return system.** If `d > 0` solves `3^{-md} + 3^{-Ld} = 1`,
then `E + 3^e · {infinite concatenations of A, B}` is a compact subset of `C(1,M)` of Hausdorff
dimension exactly `d`. -/
theorem exists_compact_dimH (d : ℝ) (hd : 0 < d)
    (hroot : (3 : ℝ) ^ (-(W.m * d)) + (3 : ℝ) ^ (-(W.L * d)) = 1) :
    ∃ K ⊆ C1 M, IsCompact K ∧ dimH K = ENNReal.ofReal d := by
  have hsum : W.wt d false + W.wt d true = 1 := by
    simp only [wt, len, Bool.false_eq_true, if_false, if_true]; rw [mul_comm d, mul_comm d]
    exact hroot
  refine ⟨Set.range W.Φ, ?_, isCompact_range W.Φ_continuous,
    le_antisymm (W.dimH_le d hd hsum) (W.le_dimH d hd hsum)⟩
  rintro _ ⟨ω, rfl⟩; exact W.Φ_mem ω

end TwoWord

end TernaryQuotients
