/-
# A certificate for the second interval (Section 4): Theorem 1.3

For `m ≥ 1` and `M = 23·3^m - 20` a positive witness gives a path of the delayed digit
automaton from `(0,0)` back to `(0,0)` through `(0,-1)` (Lemmas 4.1 and 4.2). For
`m = 4k + 3` the explicit predecessor-closed sets of Table 1 (`k ≥ 1`) and Table 3 (`k = 0`)
contain `(0,-1)` and omit `(0,0)` (Proposition 4.3), so `M_k = 621·3^{4k} - 20 ∉ 𝒱`.
-/
import TernaryQuotients.Range

namespace TernaryQuotients

open Finset

/-! ## The delayed digit automaton -/

/-- The predecessor formula (4.4): for a state `(A, d)` with top bit `α = ⌊A/2^{m-1}⌋`,
the potential predecessor for the shifted-out bit `x` and output digit `β`. -/
def predOf (m : ℕ) (σ : ℕ × ℤ) (x : ℕ) (β : ℤ) : ℕ × ℤ :=
  (2 * σ.1 + x - σ.1 / 2 ^ (m - 1) * 2 ^ m,
    3 * σ.2 - 20 * ((σ.1 / 2 ^ (m - 1) : ℕ) : ℤ) - β + 23 * (x : ℤ))

/-- A set of states closed under all valid predecessors (carry in `ℐ = [-11, 10]`). -/
def PredClosed (m : ℕ) (C : ℕ × ℤ → Prop) : Prop :=
  ∀ σ, C σ → ∀ x : ℕ, x ≤ 1 → ∀ β : ℤ, 0 ≤ β → β ≤ 1 →
    -11 ≤ (predOf m σ x β).2 → (predOf m σ x β).2 ≤ 10 → C (predOf m σ x β)

/-- The binary register `A = Σ_{i<m} a'_{j+i} 2^i` of the last `m` input digits. -/
def reg (m : ℕ) (a' j : ℕ) : ℕ := ∑ i ∈ range m, tdig a' (j + i) * 2 ^ i

lemma bits_lt (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) : ∑ i ∈ range n, f i * 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := hf n
    nlinarith [pow_pos (show (0 : ℕ) < 2 by norm_num) n]

lemma tdig_pow_mul_add (m a j : ℕ) : tdig (3 ^ m * a) (j + m) = tdig a j := by
  unfold tdig
  rw [pow_add, mul_comm (3 ^ j), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left a (by positivity)]

lemma tdig_pow_mul_lt (m a p : ℕ) (hp : p < m) : tdig (3 ^ m * a) p = 0 := by
  unfold tdig
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hp
  rw [show p + r + 1 = p + (r + 1) by ring, pow_add, mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity), pow_succ,
    show 3 ^ r * 3 * a = 3 * (3 ^ r * a) by ring, Nat.mul_mod_right]

lemma tdig_le_one {n : ℕ} (h : n ∈ D) (i : ℕ) : tdig n i ≤ 1 := h i

lemma div_pow_eq (x j : ℕ) : x / 3 ^ j = 3 * (x / 3 ^ (j + 1)) + tdig x j := by
  unfold tdig
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  omega

section Path

variable {m a b : ℕ} (hm : 1 ≤ m) (haD : a ∈ D) (hbD : b ∈ D)
  (hab : 20 * a + b = 23 * (3 ^ m * a))

/-- The forward carry `d_j = 3^{-j} Σ_{h<j} f_h 3^h` of Lemma 4.1, in closed form. -/
def carry (m a b j : ℕ) : ℤ :=
  23 * ((3 ^ m * a / 3 ^ j : ℕ) : ℤ) - 20 * ((a / 3 ^ j : ℕ) : ℤ) - ((b / 3 ^ j : ℕ) : ℤ)

/-- The state of the automaton after `j` steps. -/
def st (m a b j : ℕ) : ℕ × ℤ := (reg m (3 ^ m * a) j, carry m a b j)

include hab in
lemma carry_zero : carry m a b 0 = 0 := by
  simp only [carry, pow_zero, Nat.div_one]; push_cast; linear_combination (-1 : ℤ) * (by exact_mod_cast hab : (20 * a + b : ℤ) = 23 * (3 ^ m * a))

/-- The recurrence (4.1): `3 d_{j+1} = d_j + 20 a_j + b_j - 23 x_j`. -/
lemma carry_succ (j : ℕ) :
    3 * carry m a b (j + 1) = carry m a b j + 20 * (tdig a j : ℤ) + (tdig b j : ℤ) -
      23 * (tdig (3 ^ m * a) j : ℤ) := by
  simp only [carry]
  rw [div_pow_eq (3 ^ m * a) j, div_pow_eq a j, div_pow_eq b j]
  push_cast; ring

include haD hbD hab in
/-- **Lemma 4.1.** Every forward carry lies in `ℐ = {-11, …, 10}`. -/
lemma carry_mem (j : ℕ) : -11 ≤ carry m a b j ∧ carry m a b j ≤ 10 := by
  induction j with
  | zero => rw [carry_zero hab]; norm_num
  | succ j ih =>
    have h := carry_succ (m := m) (a := a) (b := b) j
    have h1 := tdig_le_one haD j
    have h2 := tdig_le_one hbD j
    have h3 : tdig (3 ^ m * a) j ≤ 1 := tdig_le_one ((mem_D_pow_mul m).2 haD) j
    have : (tdig a j : ℤ) ≤ 1 := by exact_mod_cast h1
    have : (tdig b j : ℤ) ≤ 1 := by exact_mod_cast h2
    have : (tdig (3 ^ m * a) j : ℤ) ≤ 1 := by exact_mod_cast h3
    omega

include hm haD in
/-- Every actual transition is one of the predecessors enumerated by (4.4). -/
lemma predOf_st (j : ℕ) :
    predOf m (st m a b (j + 1)) (tdig (3 ^ m * a) j) (tdig b j) = st m a b j := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  set a' := 3 ^ (m' + 1) * a
  have ha'D : a' ∈ D := (mem_D_pow_mul _).2 haD
  set S := ∑ i ∈ range m', tdig a' (j + 1 + i) * 2 ^ i with hS
  have hSlt : S < 2 ^ m' := bits_lt m' _ (fun i => ha'D _)
  have e1 : reg (m' + 1) a' j = tdig a' j + 2 * S := by
    rw [reg, sum_range_succ', hS, mul_sum]
    simp only [add_zero, pow_zero, mul_one]
    rw [add_comm]; congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [pow_succ]; ring_nf
  have e2 : reg (m' + 1) a' (j + 1) = S + tdig a' (j + 1 + m') * 2 ^ m' := by
    rw [reg, sum_range_succ]
  have hα : reg (m' + 1) a' (j + 1) / 2 ^ m' = tdig a' (j + 1 + m') := by
    rw [e2, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hSlt, zero_add]
  have hx : tdig a' (j + 1 + m') = tdig a j := by
    rw [show j + 1 + m' = j + (m' + 1) by ring]; exact tdig_pow_mul_add _ _ _
  simp only [predOf, st, Nat.add_sub_cancel]
  rw [hα, hx]
  refine Prod.ext ?_ ?_
  · simp only
    rw [e1, e2, hx, pow_succ, show tdig a j * (2 ^ m' * 2) = 2 * (tdig a j * 2 ^ m') by ring]
    omega
  · simp only
    have := carry_succ (m := m' + 1) (a := a) (b := b) j
    linarith

include hm in
lemma st_zero : st m a b 0 = (0, carry m a b 0) := by
  simp only [st, reg]
  congr 1
  exact sum_eq_zero (fun i hi => by
    rw [zero_add, tdig_pow_mul_lt _ _ _ (mem_range.1 hi)]; simp)

include hm hab in
lemma st_one (ha3 : a % 3 = 1) (hb3 : b % 3 = 1) : st m a b 1 = (2 ^ (m - 1), 7) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [st, Nat.add_sub_cancel]
  refine Prod.ext ?_ ?_
  · simp only [reg]
    rw [sum_range_succ, sum_eq_zero (fun i hi => by
      rw [show 1 + i = i + 1 by ring, tdig_pow_mul_lt _ _ _ (by simp at hi; omega)]; simp)]
    rw [show 1 + m' = 0 + (m' + 1) by ring, tdig_pow_mul_add, tdig_zero, ha3]; simp
  · simp only
    have h := carry_succ (m := m' + 1) (a := a) (b := b) 0
    rw [carry_zero hab, tdig_zero, tdig_zero, tdig_zero, ha3, hb3] at h
    have : (3 ^ (m' + 1) * a) % 3 = 0 := by
      rw [show 3 ^ (m' + 1) * a = 3 * (3 ^ m' * a) by ring, Nat.mul_mod_right]
    rw [this] at h
    push_cast at h; linarith

include hab in
lemma st_eventually : ∃ J, 1 ≤ J ∧ st m a b J = (0, 0) := by
  refine ⟨3 ^ m * a + b + 1, by omega, ?_⟩
  set J := 3 ^ m * a + b + 1 with hJdef
  have hJJ : J < 3 ^ J := Nat.lt_pow_self (n := J) (a := 3) (by norm_num)
  have hJ : 3 ^ m * a + b < 3 ^ J := by omega
  have ha : a ≤ 3 ^ m * a := Nat.le_mul_of_pos_left a (by positivity)
  simp only [st]
  refine Prod.ext ?_ ?_
  · simp only [reg]
    exact sum_eq_zero (fun i _ => by
      have : 3 ^ m * a / 3 ^ (J + i) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le
        (show 3 ^ m * a < 3 ^ J by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [tdig, this])
  · simp only [carry]
    rw [Nat.div_eq_of_lt (by omega : 3 ^ m * a < 3 ^ J), Nat.div_eq_of_lt (by omega : a < 3 ^ J),
      Nat.div_eq_of_lt (by omega : b < 3 ^ J)]
    simp

end Path

/-- **Lemma 4.2.** If a predecessor-closed set of states contains `(0,-1)` and omits `(0,0)`,
then `M = 23·3^m - 20` has no positive witness. -/
theorem not_mem_V_of_predClosed {m : ℕ} (hm : 1 ≤ m) {C : ℕ × ℤ → Prop}
    (hC : PredClosed m C) (h1 : C (0, -1)) (h0 : ¬ C (0, 0)) : 23 * 3 ^ m - 20 ∉ V := by
  rintro ⟨-, N, hN, hND, hMN⟩
  set M := 23 * 3 ^ m - 20 with hMdef
  have h20 : 20 ≤ 23 * 3 ^ m := by
    have : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hM3 : M % 3 = 1 := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [hMdef, pow_succ]; omega
  -- normalize the witness so that its units digit is `1`
  obtain ⟨v, a, rfl, ha3⟩ := exists_pow_mul hN
  have haD : a ∈ D := (mem_D_pow_mul v).1 hND
  have ha1 : a % 3 = 1 := by have := mod_three_le_one_of_mem_D haD; omega
  set b := M * a with hb
  have hbD : b ∈ D := (mem_D_pow_mul v).1 (by rw [hb, ← mul_assoc, mul_comm (3 ^ v) M, mul_assoc]; exact hMN)
  have hb3 : b % 3 = 1 := by rw [hb, Nat.mul_mod, hM3, ha1]
  have hab : 20 * a + b = 23 * (3 ^ m * a) := by
    rw [hb, hMdef, Nat.sub_mul]; have : 20 * a ≤ 23 * 3 ^ m * a := by nlinarith
    rw [← mul_assoc]; omega
  -- the first return to `(0,0)`
  have hex : ∃ j, 1 ≤ j ∧ st m a b j = (0, 0) := st_eventually hab
  classical
  obtain ⟨hj₀1, hj₀0⟩ := Nat.find_spec hex
  have hs1 := st_one hm hab ha1 hb3
  have hj₀2 : 2 ≤ Nat.find hex := by
    by_contra h; push_neg at h
    have h1' : Nat.find hex = 1 := by omega
    rw [h1', hs1] at hj₀0; simp at hj₀0
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 + 1 := ⟨Nat.find hex - 2, by omega⟩
  have hne : st m a b (i + 1) ≠ (0, 0) := fun h =>
    Nat.find_min hex (show i + 1 < Nat.find hex by omega) ⟨by omega, h⟩
  -- the carries are bounded
  have hcar : ∀ j, -11 ≤ (st m a b j).2 ∧ (st m a b j).2 ≤ 10 := fun j => carry_mem haD hbD hab j
  -- the state before the first return is `(0,-1)`
  have hprev : st m a b (i + 1) = (0, -1) := by
    have e := predOf_st hm haD (b := b) (i + 1)
    rw [← hi, hj₀0] at e
    have hc := hcar (i + 1)
    have hx := tdig_le_one ((mem_D_pow_mul m).2 haD) (i + 1)
    have hβ := tdig_le_one hbD (i + 1)
    rw [← e] at hne hc ⊢
    simp only [predOf, Nat.zero_div, zero_mul, mul_zero, Nat.cast_zero, sub_zero, zero_add,
      Nat.zero_sub, tsub_zero] at hne hc ⊢
    have hx0 : tdig (3 ^ m * a) (i + 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with h | h; · exact h
      · rw [h] at hc; push_cast at hc; omega
    rw [hx0] at hne ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hβ with h | h <;> rw [h] at hne ⊢ <;> simp at hne ⊢
  -- walk backwards through the closed set
  have hback : ∀ t, t ≤ i + 1 → C (st m a b (i + 1 - t)) := by
    intro t ht
    induction t with
    | zero => simpa [hprev] using h1
    | succ t ih =>
      have e := predOf_st hm haD (b := b) (i + 1 - (t + 1))
      rw [show i + 1 - (t + 1) + 1 = i + 1 - t by omega] at e
      rw [← e]
      have hc := hcar (i + 1 - (t + 1))
      rw [← e] at hc
      exact hC _ (ih (by omega)) _ (tdig_le_one ((mem_D_pow_mul m).2 haD) _) _
        (by positivity) (by exact_mod_cast tdig_le_one hbD _) hc.1 hc.2
  have := hback (i + 1) le_rfl
  rw [Nat.sub_self, st_zero hm, carry_zero hab] at this
  exact h0 this

/-! ## The certificate for `k ≥ 1` (Table 1) -/

/-- `T_j = (16^j - 1)/5`. -/
def T (j : ℕ) : ℕ := (16 ^ j - 1) / 5

lemma five_mul_T (j : ℕ) : 5 * T j + 1 = 16 ^ j := by
  have h1 : 16 ^ j % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : 1 ≤ 16 ^ j := Nat.one_le_pow _ _ (by norm_num)
  unfold T; omega

lemma T_succ (j : ℕ) : T (j + 1) = 16 * T j + 3 := by
  have h1 := five_mul_T j
  have h2 := five_mul_T (j + 1)
  rw [pow_succ] at h2; omega

lemma T_one : T 1 = 3 := by decide

lemma T_mono {i j : ℕ} (h : i ≤ j) : T i ≤ T j := by
  have := five_mul_T i; have := five_mul_T j
  have : 16 ^ i ≤ 16 ^ j := Nat.pow_le_pow_right (by norm_num) h
  omega

lemma T_pos {j : ℕ} (h : 1 ≤ j) : 3 ≤ T j := T_one ▸ T_mono h

/-- `V = (3 T_{k+1} - 1)/2`. -/
def Vr (k : ℕ) : ℕ := (3 * T (k + 1) - 1) / 2

lemma Vr_eq (k : ℕ) : Vr k = 24 * T k + 4 := by
  unfold Vr; rw [T_succ]; omega

/-- The carry sets of the certificate. -/
def Zs : Finset ℤ := {-10, -9, -4, -3, -1}
def Os : Finset ℤ := {-8, -7, -5, -4, 10}
def Ps : Finset ℤ := {-2, -1, 1, 2, 7, 8, 10}
def Pps : Finset ℤ := {-2, -1, 1, 2, 7, 8, 10, 4, 5}
def Qs : Finset ℤ := {-7, -6, -4, -3, 2, 3, 5, 6}
def Rs : Finset ℤ := {-10, -9, 5, 6, 8, 9}
def Ss : Finset ℤ := {1, 2, 4, 5, 10}
def Us : Finset ℤ := {-8, -7, -5, -4}
def Ups : Finset ℤ := {-8, -7, -5, -4, -6, -3}
def Ws : Finset ℤ := {2, 3, 5, 6}
def Wps : Finset ℤ := {2, 3, 5, 6, 4, 7}
def Hs : Finset ℤ := {5, 6, 8, 9}
def I0s : Finset ℤ := {-10, -9}
def J0s : Finset ℤ := {-11, -6, -5, -3, -2}
def K0s : Finset ℤ := {-10, -9, -7, -6, 8, 9}
def Ns : Finset ℤ := {-8, -7, -5, -4}

/-- The set `𝒮_m` of Table 1, `m = 4k + 3`, one constructor per row. -/
inductive Cert (k : ℕ) : ℕ × ℤ → Prop
  | z {A d} : A = 0 → d ∈ Zs → Cert k (A, d)
  | o {A d} : A = 1 → d ∈ Os → Cert k (A, d)
  | p {j A d} : 1 ≤ j → j ≤ k → A = T j → d ∈ Ps → Cert k (A, d)
  | pk {A d} : A = T (k + 1) → d ∈ Pps → Cert k (A, d)
  | q {j A d} : 1 ≤ j → j ≤ k + 1 → A = 2 * T j → d ∈ Qs → Cert k (A, d)
  | r {j A d} : 1 ≤ j → j ≤ k → A = 4 * T j → d ∈ Rs → Cert k (A, d)
  | s {j A d} : 1 ≤ j → j ≤ k → A = 4 * T j + 1 → d ∈ Ss → Cert k (A, d)
  | u {j A d} : 1 ≤ j → j < k → A = 8 * T j + 1 → d ∈ Us → Cert k (A, d)
  | uk {A d} : A = 8 * T k + 1 → d ∈ Ups → Cert k (A, d)
  | w {j A d} : 1 ≤ j → j < k → A = 8 * T j + 2 → d ∈ Ws → Cert k (A, d)
  | wk {A d} : A = 8 * T k + 2 → d ∈ Wps → Cert k (A, d)
  | h {j A d} : 1 ≤ j → j ≤ k → A = T (j + 1) + 1 → d ∈ Hs → Cert k (A, d)
  | i0 {A d} : A = T (k + 1) - 1 → d ∈ I0s → Cert k (A, d)
  | i1 {A d} : A = Vr k - 1 → d ∈ I0s → Cert k (A, d)
  | jr {A d} : A = Vr k → d ∈ J0s → Cert k (A, d)
  | kr {A d} : A = Vr k + 1 → d ∈ K0s → Cert k (A, d)
  | nr {A d} : A = 2 * T (k + 1) - 1 → d ∈ Ns → Cert k (A, d)

/-- The finite carry calculation `{3d - 20α - β + 23x : d ∈ S, β ∈ {0,1}} ∩ ℐ ⊆ tgt`. -/
def ImgSub (S : Finset ℤ) (α x : ℤ) (tgt : Finset ℤ) : Prop :=
  ∀ d ∈ S, ∀ β ∈ ({0, 1} : Finset ℤ), -11 ≤ 3 * d - 20 * α - β + 23 * x →
    3 * d - 20 * α - β + 23 * x ≤ 10 → 3 * d - 20 * α - β + 23 * x ∈ tgt

instance (S : Finset ℤ) (α x : ℤ) (tgt : Finset ℤ) : Decidable (ImgSub S α x tgt) := by
  unfold ImgSub; infer_instance

/-! Table 2: all carry images, each a finite computation. -/
lemma c_Z0 : ImgSub Zs 0 0 Zs := by decide
lemma c_Z1 : ImgSub Zs 0 1 Os := by decide
lemma c_O0 : ImgSub Os 0 0 ∅ := by decide
lemma c_O1 : ImgSub Os 0 1 Ps := by decide
lemma c_P0 : ImgSub Ps 0 0 Qs := by decide
lemma c_P1 : ImgSub Ps 0 1 ∅ := by decide
lemma c_Pp0 : ImgSub Pps 0 0 Qs := by decide
lemma c_Pp1 : ImgSub Pps 0 1 ∅ := by decide
lemma c_Q0 : ImgSub Qs 0 0 Rs := by decide
lemma c_Q1 : ImgSub Qs 0 1 Ss := by decide
lemma c_Qk0 : ImgSub Qs 1 0 J0s := by decide
lemma c_Qk1 : ImgSub Qs 1 1 K0s := by decide
lemma c_R0 : ImgSub Rs 0 0 ∅ := by decide
lemma c_R1 : ImgSub Rs 0 1 Us := by decide
lemma c_S0 : ImgSub Ss 0 0 Ws := by decide
lemma c_S1 : ImgSub Ss 0 1 ∅ := by decide
lemma c_U0 : ImgSub Us 0 0 ∅ := by decide
lemma c_U1 : ImgSub Us 0 1 Ps := by decide
lemma c_Uk0 : ImgSub Ups 0 0 I0s := by decide
lemma c_Uk1 : ImgSub Ups 0 1 Pps := by decide
lemma c_W0 : ImgSub Ws 0 0 Hs := by decide
lemma c_W1 : ImgSub Ws 0 1 ∅ := by decide
lemma c_Wk0 : ImgSub Wps 0 0 Hs := by decide
lemma c_Wk1 : ImgSub Wps 0 1 ∅ := by decide
lemma c_H0 : ImgSub Hs 0 0 ∅ := by decide
lemma c_H1 : ImgSub Hs 0 1 ∅ := by decide
lemma c_I00 : ImgSub I0s 0 0 ∅ := by decide
lemma c_I01 : ImgSub I0s 0 1 Ns := by decide
lemma c_I10 : ImgSub I0s 1 0 ∅ := by decide
lemma c_I11 : ImgSub I0s 1 1 ∅ := by decide
lemma c_J0 : ImgSub J0s 1 0 ∅ := by decide
lemma c_J1 : ImgSub J0s 1 1 Ups := by decide
lemma c_K0 : ImgSub K0s 1 0 Wps := by decide
lemma c_K1 : ImgSub K0s 1 1 ∅ := by decide
lemma c_N0 : ImgSub Ns 1 0 ∅ := by decide
lemma c_N1 : ImgSub Ns 1 1 I0s := by decide

lemma Us_sub_Ups : Us ⊆ Ups := by decide
lemma Ws_sub_Wps : Ws ⊆ Wps := by decide

/-- Applying a carry check to a concrete predecessor. -/
lemma img_apply {S tgt : Finset ℤ} {α x : ℤ} (h : ImgSub S α x tgt) {d β : ℤ} (hd : d ∈ S)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (h1 : -11 ≤ 3 * d - 20 * α - β + 23 * x)
    (h2 : 3 * d - 20 * α - β + 23 * x ≤ 10) : 3 * d - 20 * α - β + 23 * x ∈ tgt :=
  h d hd β (by rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;> simp) h1 h2

/-- **Proposition 4.3 (closure).** For every `k ≥ 1` the set of Table 1 is closed under all
predecessors (4.4) with `m = 4k + 3`. -/
theorem cert_closed {k : ℕ} (hk : 1 ≤ k) : PredClosed (4 * k + 3) (Cert k) := by
  intro σ hσ x hx β hβ0 hβ1 hv1 hv2
  have hX := five_mul_T k
  have hTk := T_pos hk
  have hT1 := T_succ k
  have hV := Vr_eq k
  have h4 : 2 ^ (4 * k + 3 - 1) = 4 * 16 ^ k := by
    rw [show 4 * k + 3 - 1 = 2 + 4 * k by omega, pow_add, pow_mul]; norm_num
  have h8 : 2 ^ (4 * k + 3) = 8 * 16 ^ k := by
    rw [show 4 * k + 3 = 3 + 4 * k by omega, pow_add, pow_mul]; norm_num
  set X := 16 ^ k
  -- the top bit
  have hα0 : ∀ A, A < 4 * X → A / 2 ^ (4 * k + 3 - 1) = 0 := fun A hA => by
    rw [h4]; exact Nat.div_eq_of_lt hA
  have hα1 : ∀ A, 4 * X ≤ A → A < 8 * X → A / 2 ^ (4 * k + 3 - 1) = 1 := fun A h1 h2 => by
    rw [h4]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  obtain ⟨A, d⟩ := σ
  have hx' : x = 0 ∨ x = 1 := by omega
  cases hσ with
  | z hA hd =>
    subst hA
    simp only [predOf, Nat.zero_div, zero_mul, Nat.cast_zero, mul_zero, sub_zero, zero_add,
      Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · exact Cert.z rfl (by simpa using img_apply c_Z0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · exact Cert.o rfl (by simpa using img_apply c_Z1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | o hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 1 (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · simpa using img_apply c_O0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · exact Cert.p (j := 1) le_rfl hk (by rw [T_one]) (by simpa using img_apply c_O1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | @p j _ _ hj1 hjk hA hd =>
    subst hA
    have := T_mono hjk
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · exact Cert.q hj1 (by omega) (by simp) (by simpa using img_apply c_P0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · simpa using img_apply c_P1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | pk hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · exact Cert.q (j := k + 1) (by omega) le_rfl (by simp) (by simpa using img_apply c_Pp0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · simpa using img_apply c_Pp1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | @q j _ _ hj1 hjk hA hd =>
    subst hA
    rcases (by omega : j ≤ k ∨ j = k + 1) with hjk' | rfl
    · have := T_mono hjk'
      simp only [predOf] at hv1 hv2 ⊢
      rw [hα0 _ (by omega)] at hv1 hv2 ⊢
      simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
      rcases hx' with rfl | rfl
      · exact Cert.r hj1 hjk' (by ring) (by simpa using img_apply c_Q0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
      · exact Cert.s hj1 hjk' (by ring) (by simpa using img_apply c_Q1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · simp only [predOf] at hv1 hv2 ⊢
      rw [hα1 _ (by omega) (by omega)] at hv1 hv2 ⊢
      simp only [one_mul, Nat.cast_one, mul_one] at hv1 hv2 ⊢
      rw [h8] at ⊢
      rcases hx' with rfl | rfl
      · exact Cert.jr (by omega) (by simpa using img_apply c_Qk0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
      · exact Cert.kr (by omega) (by simpa using img_apply c_Qk1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | @r j _ _ hj1 hjk hA hd =>
    subst hA
    have := T_mono hjk
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · simpa using img_apply c_R0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · have hd' := img_apply c_R1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
      rcases (by omega : j < k ∨ j = k) with hjk' | rfl
      · exact Cert.u hj1 hjk' (by ring) (by simpa using hd')
      · exact Cert.uk (by ring) (Us_sub_Ups (by simpa using hd'))
  | @s j _ _ hj1 hjk hA hd =>
    subst hA
    have := T_mono hjk
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · have hd' := img_apply c_S0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
      rcases (by omega : j < k ∨ j = k) with hjk' | rfl
      · exact Cert.w hj1 hjk' (by ring) (by simpa using hd')
      · exact Cert.wk (by ring) (Ws_sub_Wps (by simpa using hd'))
    · simpa using img_apply c_S1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | @u j _ _ hj1 hjk hA hd =>
    subst hA
    have := T_mono hjk.le
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · simpa using img_apply c_U0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · exact Cert.p (j := j + 1) (by omega) (by omega) (by rw [T_succ]; ring)
        (by simpa using img_apply c_U1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | uk hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · exact Cert.i0 (by omega) (by simpa using img_apply c_Uk0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · exact Cert.pk (by omega) (by simpa using img_apply c_Uk1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | @w j _ _ hj1 hjk hA hd =>
    subst hA
    have := T_mono hjk.le
    have := T_succ j
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · exact Cert.h hj1 hjk.le (by omega) (by simpa using img_apply c_W0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · simpa using img_apply c_W1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | wk hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · exact Cert.h hk le_rfl (by omega) (by simpa using img_apply c_Wk0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · simpa using img_apply c_Wk1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | @h j _ _ hj1 hjk hA hd =>
    subst hA
    have := T_mono (show j + 1 ≤ k + 1 by omega)
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · simpa using img_apply c_H0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · simpa using img_apply c_H1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | i0 hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα0 _ (by omega)] at hv1 hv2 ⊢
    simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · simpa using img_apply c_I00 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · exact Cert.nr (by omega) (by simpa using img_apply c_I01 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | i1 hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα1 _ (by omega) (by omega)] at hv1 hv2 ⊢
    simp only [one_mul, Nat.cast_one, mul_one] at hv1 hv2 ⊢
    rcases hx' with rfl | rfl
    · simpa using img_apply c_I10 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · simpa using img_apply c_I11 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | jr hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα1 _ (by omega) (by omega)] at hv1 hv2 ⊢
    simp only [one_mul, Nat.cast_one, mul_one] at hv1 hv2 ⊢
    rw [h8]
    rcases hx' with rfl | rfl
    · simpa using img_apply c_J0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · exact Cert.uk (by omega) (by simpa using img_apply c_J1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
  | kr hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα1 _ (by omega) (by omega)] at hv1 hv2 ⊢
    simp only [one_mul, Nat.cast_one, mul_one] at hv1 hv2 ⊢
    rw [h8]
    rcases hx' with rfl | rfl
    · exact Cert.wk (by omega) (by simpa using img_apply c_K0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))
    · simpa using img_apply c_K1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
  | nr hA hd =>
    subst hA
    simp only [predOf] at hv1 hv2 ⊢
    rw [hα1 _ (by omega) (by omega)] at hv1 hv2 ⊢
    simp only [one_mul, Nat.cast_one, mul_one] at hv1 hv2 ⊢
    rw [h8]
    rcases hx' with rfl | rfl
    · simpa using img_apply c_N0 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2)
    · exact Cert.i1 (by omega) (by simpa using img_apply c_N1 hd hβ0 hβ1 (by simpa using hv1) (by simpa using hv2))

lemma cert_mem {k : ℕ} : Cert k (0, -1) := Cert.z rfl (by decide)

lemma cert_not_mem {k : ℕ} (hk : 1 ≤ k) : ¬ Cert k (0, 0) := by
  have hTk := T_pos hk
  have := T_succ k
  have := Vr_eq k
  intro h
  cases h with
  | z _ hd => exact absurd hd (by decide)
  | o hA _ => omega
  | p hj1 _ hA _ => have := T_pos hj1; omega
  | pk hA _ => omega
  | q hj1 _ hA _ => have := T_pos hj1; omega
  | r hj1 _ hA _ => have := T_pos hj1; omega
  | s _ _ hA _ => omega
  | u _ _ hA _ => omega
  | uk hA _ => omega
  | w _ _ hA _ => omega
  | wk hA _ => omega
  | h _ _ hA _ => omega
  | i0 hA _ => omega
  | i1 hA _ => omega
  | jr hA _ => omega
  | kr hA _ => omega
  | nr hA _ => omega

/-! ## The base case `k = 0` (Table 3) -/

/-- The carry values of Table 3, row by register. -/
def cert0 : ℕ → Finset ℤ
  | 0 => {-10, -9, -4, -3, -1, 3, 4, 6, 7, 8, 9}
  | 1 => {-8, -7, -6, -5, -4, -3, 10}
  | 2 => {-10, -9, 3, 4, 6, 7}
  | 3 => {-10, -9, -2, -1, 1, 2, 4, 5, 7, 8, 10}
  | 4 => {-11, -6, -5, -3, -2, 8, 9}
  | 5 => {-10, -9, -8, -7, -6, -5, -4, 8, 9}
  | 6 => {-7, -6, -4, -3, 2, 3, 5, 6}
  | 7 => {-10, -9, -8, -7, -5, -4}
  | _ => ∅

/-- The 260 integer checks of Table 3. -/
lemma cert0_check : ∀ A ∈ range 8, ∀ d ∈ cert0 A, ∀ x ∈ range 2, ∀ β ∈ ({0, 1} : Finset ℤ),
    -11 ≤ 3 * d - 20 * ((A / 4 : ℕ) : ℤ) - β + 23 * (x : ℤ) →
    3 * d - 20 * ((A / 4 : ℕ) : ℤ) - β + 23 * (x : ℤ) ≤ 10 →
    3 * d - 20 * ((A / 4 : ℕ) : ℤ) - β + 23 * (x : ℤ) ∈ cert0 (2 * A + x - A / 4 * 8) := by
  decide

lemma card_cert0 : ∑ A ∈ range 8, (cert0 A).card = 65 := by decide

theorem cert0_closed : PredClosed 3 (fun σ => σ.1 < 8 ∧ σ.2 ∈ cert0 σ.1) := by
  rintro ⟨A, d⟩ ⟨hA, hd⟩ x hx β hβ0 hβ1 hv1 hv2
  simp only [predOf, show 3 - 1 = 2 by rfl, show (2 : ℕ) ^ 2 = 4 by rfl,
    show (2 : ℕ) ^ 3 = 8 by rfl] at hv1 hv2 ⊢
  have hβ : β ∈ ({0, 1} : Finset ℤ) := by rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;> simp
  have := cert0_check A (mem_range.2 hA) d hd x (mem_range.2 (by omega)) β hβ hv1 hv2
  refine ⟨?_, this⟩
  have : A / 4 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> rw [h] <;> omega

/-! ## Theorem 1.3 -/

/-- The family `M_k = 621·3^{4k} - 20`. -/
def Mk (k : ℕ) : ℕ := 621 * 3 ^ (4 * k) - 20

lemma Mk_eq (k : ℕ) : Mk k = 23 * 3 ^ (4 * k + 3) - 20 := by
  rw [Mk, pow_add]; ring_nf

/-- No member of the family is a quotient. -/
theorem Mk_not_mem_V (k : ℕ) : Mk k ∉ V := by
  rw [Mk_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact not_mem_V_of_predClosed (by norm_num) cert0_closed ⟨by norm_num, by decide⟩
      (fun h => absurd h.2 (by decide))
  · exact not_mem_V_of_predClosed (by omega) (cert_closed hk) cert_mem (cert_not_mem hk)

lemma Mk_mod_three (k : ℕ) : Mk k % 3 = 1 := by
  rw [Mk_eq]
  obtain ⟨u, hu⟩ : 3 ∣ 3 ^ (4 * k + 3) := dvd_pow_self 3 (by omega)
  have : 1 ≤ 3 ^ (4 * k + 3) := Nat.one_le_pow _ _ (by norm_num)
  rw [hu] at this ⊢; omega

lemma Mk_pos (k : ℕ) : 0 < Mk k := by
  rw [Mk_eq]; have : 1 ≤ 3 ^ (4 * k + 3) := Nat.one_le_pow _ _ (by norm_num); omega

/-- `M_k` lies in the second interval at scale `3^{m+2}`, `m = 4k + 3`. -/
lemma Mk_second_interval (k : ℕ) :
    2 * 3 ^ (4 * k + 5) < Mk k ∧ Mk k < 3 ^ (4 * k + 6) := by
  rw [Mk_eq]
  have h : 27 ≤ 3 ^ (4 * k + 3) := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (4 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e5 : 3 ^ (4 * k + 5) = 3 ^ (4 * k + 3) * 9 := by
    rw [show 4 * k + 5 = 4 * k + 3 + 2 by ring, pow_add]; norm_num
  have e6 : 3 ^ (4 * k + 6) = 3 ^ (4 * k + 3) * 27 := by
    rw [show 4 * k + 6 = 4 * k + 3 + 3 by ring, pow_add]; norm_num
  rw [e5, e6]
  omega

/-- **Theorem 1.3 (primitive exceptions).** `M_k = 621·3^{4k} - 20 ∈ ℱ` for every `k ≥ 0`. -/
theorem Mk_mem_F (k : ℕ) : Mk k ∈ F := by
  refine ⟨Mk_pos k, Mk_not_mem_V k, ?_, ?_⟩
  · rintro ⟨-, h⟩
    rw [low3_of_mod (by rw [Mk_mod_three]; norm_num), Mk_mod_three] at h
    norm_num at h
  · rintro ⟨-, j, hj1, hj2⟩
    obtain ⟨h1, h2⟩ := Mk_second_interval k
    rcases le_or_gt j (4 * k + 5) with h | h
    · have : 3 ^ j ≤ 3 ^ (4 * k + 5) := Nat.pow_le_pow_right (by norm_num) h
      omega
    · have : 3 ^ (4 * k + 6) ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) h
      omega

lemma Mk_strictMono : StrictMono Mk := by
  intro i j hij
  rw [Mk_eq, Mk_eq]
  have : 3 ^ (4 * i + 3) < 3 ^ (4 * j + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : 1 ≤ 3 ^ (4 * i + 3) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- **Theorem 1.3, second assertion.** `ℱ` contains infinitely many integers prime to `3`. -/
theorem F_coprime_infinite : {M | M ∈ F ∧ ¬ 3 ∣ M}.Infinite :=
  Set.infinite_of_injective_forall_mem Mk_strictMono.injective
    (fun k => ⟨Mk_mem_F k, fun h => by have := Mk_mod_three k; omega⟩)

/-- The smallest member: `601 ∉ 𝒱`. -/
example : Mk 0 = 601 := by decide

end TernaryQuotients
