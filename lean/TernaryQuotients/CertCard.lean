import TernaryQuotients.Family
import Mathlib.Data.Set.Card

/-!
# Proposition 4.3: the certificate has exactly `38k + 50` states

`Cert k` (Family.lean) is the predicate "`(A, d)` is a state of Table 1".  Here we realise it
as an explicit `Finset`, indexed by the rows `(t, j)` of Table 1 (tag `t = 0, …, 16` in table
order, index `j`), show that distinct rows have distinct registers (for `k ≥ 1`), and compute
the cardinality `38k + 50`.
-/

namespace TernaryQuotients

open Finset

/-- Register of row `(t, j)` of Table 1. -/
def regOf (k : ℕ) (q : ℕ × ℕ) : ℕ :=
  match q.1 with
  | 0 => 0
  | 1 => 1
  | 2 => T q.2
  | 3 => T (k + 1)
  | 4 => 2 * T q.2
  | 5 => 4 * T q.2
  | 6 => 4 * T q.2 + 1
  | 7 => 8 * T q.2 + 1
  | 8 => 8 * T k + 1
  | 9 => 8 * T q.2 + 2
  | 10 => 8 * T k + 2
  | 11 => T (q.2 + 1) + 1
  | 12 => T (k + 1) - 1
  | 13 => Vr k - 1
  | 14 => Vr k
  | 15 => Vr k + 1
  | _ => 2 * T (k + 1) - 1

/-- Carry set of the row with tag `t`. -/
def fibOf (t : ℕ) : Finset ℤ :=
  match t with
  | 0 => Zs
  | 1 => Os
  | 2 => Ps
  | 3 => Pps
  | 4 => Qs
  | 5 => Rs
  | 6 => Ss
  | 7 => Us
  | 8 => Ups
  | 9 => Ws
  | 10 => Wps
  | 11 => Hs
  | 12 => I0s
  | 13 => I0s
  | 14 => J0s
  | 15 => K0s
  | _ => Ns

/-- Index range of the rows. -/
def valid (k : ℕ) (q : ℕ × ℕ) : Prop :=
  match q.1 with
  | 2 => 1 ≤ q.2 ∧ q.2 ≤ k
  | 4 => 1 ≤ q.2 ∧ q.2 ≤ k + 1
  | 5 => 1 ≤ q.2 ∧ q.2 ≤ k
  | 6 => 1 ≤ q.2 ∧ q.2 ≤ k
  | 7 => 1 ≤ q.2 ∧ q.2 < k
  | 9 => 1 ≤ q.2 ∧ q.2 < k
  | 11 => 1 ≤ q.2 ∧ q.2 ≤ k
  | _ => q.2 = 0

instance (k : ℕ) : DecidablePred (valid k) := by
  intro q; unfold valid; split <;> infer_instance

/-- The rows of Table 1. -/
def idx (k : ℕ) : Finset (ℕ × ℕ) := (range 17 ×ˢ range (k + 2)).filter (valid k)

/-- The certificate `𝒮_m` as an explicit finite set. -/
def certSet (k : ℕ) : Finset (ℕ × ℤ) :=
  (idx k).biUnion (fun q => (fibOf q.1).image (fun d => (regOf k q, d)))

lemma mem_certSet_of {k A : ℕ} {d : ℤ} (q : ℕ × ℕ) (ht : q.1 < 17) (hj : q.2 < k + 2)
    (hv : valid k q) (hd : d ∈ fibOf q.1) (hA : A = regOf k q) : (A, d) ∈ certSet k := by
  simp only [certSet, idx, mem_biUnion, mem_filter, mem_product, mem_range, mem_image]
  exact ⟨q, ⟨⟨ht, hj⟩, hv⟩, d, hd, by rw [hA]⟩

theorem mem_certSet_iff (k : ℕ) (p : ℕ × ℤ) : p ∈ certSet k ↔ Cert k p := by
  constructor
  · intro h
    simp only [certSet, idx, mem_biUnion, mem_filter, mem_product, mem_range, mem_image] at h
    obtain ⟨⟨t, j⟩, ⟨⟨ht, hj⟩, hv⟩, d, hd, rfl⟩ := h
    simp only at ht hj hv hd ⊢
    interval_cases t <;> simp only [valid, regOf, fibOf] at hv hd ⊢
    · exact Cert.z rfl hd
    · exact Cert.o rfl hd
    · exact Cert.p hv.1 hv.2 rfl hd
    · exact Cert.pk rfl hd
    · exact Cert.q hv.1 hv.2 rfl hd
    · exact Cert.r hv.1 hv.2 rfl hd
    · exact Cert.s hv.1 hv.2 rfl hd
    · exact Cert.u hv.1 hv.2 rfl hd
    · exact Cert.uk rfl hd
    · exact Cert.w hv.1 hv.2 rfl hd
    · exact Cert.wk rfl hd
    · exact Cert.h hv.1 hv.2 rfl hd
    · exact Cert.i0 rfl hd
    · exact Cert.i1 rfl hd
    · exact Cert.jr rfl hd
    · exact Cert.kr rfl hd
    · exact Cert.nr rfl hd
  · intro h
    cases h with
    | z hA hd => exact mem_certSet_of (0, 0) (by norm_num) (by simp) rfl hd hA
    | o hA hd => exact mem_certSet_of (1, 0) (by norm_num) (by simp) rfl hd hA
    | @p j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (2, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | pk hA hd => exact mem_certSet_of (3, 0) (by norm_num) (by simp) rfl hd hA
    | @q j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (4, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | @r j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (5, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | @s j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (6, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | @u j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (7, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | uk hA hd => exact mem_certSet_of (8, 0) (by norm_num) (by simp) rfl hd hA
    | @w j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (9, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | wk hA hd => exact mem_certSet_of (10, 0) (by norm_num) (by simp) rfl hd hA
    | @h j _ _ h1 h2 hA hd =>
      exact mem_certSet_of (11, j) (by norm_num) (by simp; omega) ⟨h1, h2⟩ hd hA
    | i0 hA hd => exact mem_certSet_of (12, 0) (by norm_num) (by simp) rfl hd hA
    | i1 hA hd => exact mem_certSet_of (13, 0) (by norm_num) (by simp) rfl hd hA
    | jr hA hd => exact mem_certSet_of (14, 0) (by norm_num) (by simp) rfl hd hA
    | kr hA hd => exact mem_certSet_of (15, 0) (by norm_num) (by simp) rfl hd hA
    | nr hA hd => exact mem_certSet_of (16, 0) (by norm_num) (by simp) rfl hd hA

/-! ### Distinct rows have distinct registers -/

lemma T_mod (j : ℕ) (hj : 1 ≤ j) : T j % 16 = 3 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [T_succ]; omega

lemma T_strictMono : StrictMono T := by
  intro i j h
  have := five_mul_T i; have := five_mul_T j
  have : 16 ^ i < 16 ^ j := Nat.pow_lt_pow_right (by norm_num) h
  omega

lemma T_inj {i j : ℕ} : T i = T j ↔ i = j := T_strictMono.injective.eq_iff

/-- Residue class of the register modulo `16`, by row tag. -/
def cls (t : ℕ) : ℕ := [0, 1, 3, 3, 6, 12, 13, 9, 9, 10, 10, 4, 2, 11, 12, 13, 5].getD t 0

lemma reg_mod {k : ℕ} (hk : 1 ≤ k) {q : ℕ × ℕ} (hq : q ∈ idx k) : regOf k q % 16 = cls q.1 := by
  obtain ⟨t, j⟩ := q
  simp only [idx, mem_filter, mem_product, mem_range] at hq
  obtain ⟨⟨ht, _⟩, hv⟩ := hq
  have hk1 := T_mod (k + 1) (by omega)
  have hk0 := T_mod k hk
  have hV := Vr_eq k
  simp only at ht hv ⊢
  interval_cases t <;> simp only [valid, regOf, cls] at hv ⊢ <;> try rfl
  all_goals first
    | (have := T_mod j hv.1; simp; omega)
    | (have := T_mod (j + 1) (by omega); simp; omega)
    | (simp; omega)

lemma cls_eq' : ∀ t t' : Fin 17, cls t = cls t' →
    (t : ℕ) = t' ∨ ((t : ℕ) = 2 ∧ (t' : ℕ) = 3) ∨ ((t : ℕ) = 3 ∧ (t' : ℕ) = 2) ∨
      ((t : ℕ) = 7 ∧ (t' : ℕ) = 8) ∨ ((t : ℕ) = 8 ∧ (t' : ℕ) = 7) ∨
      ((t : ℕ) = 9 ∧ (t' : ℕ) = 10) ∨ ((t : ℕ) = 10 ∧ (t' : ℕ) = 9) ∨
      ((t : ℕ) = 5 ∧ (t' : ℕ) = 14) ∨ ((t : ℕ) = 14 ∧ (t' : ℕ) = 5) ∨
      ((t : ℕ) = 6 ∧ (t' : ℕ) = 15) ∨ ((t : ℕ) = 15 ∧ (t' : ℕ) = 6) := by
  decide

lemma cls_eq (t : ℕ) (ht : t < 17) (t' : ℕ) (ht' : t' < 17) (h : cls t = cls t') :
    t = t' ∨ (t = 2 ∧ t' = 3) ∨ (t = 3 ∧ t' = 2) ∨ (t = 7 ∧ t' = 8) ∨ (t = 8 ∧ t' = 7) ∨
      (t = 9 ∧ t' = 10) ∨ (t = 10 ∧ t' = 9) ∨ (t = 5 ∧ t' = 14) ∨ (t = 14 ∧ t' = 5) ∨
      (t = 6 ∧ t' = 15) ∨ (t = 15 ∧ t' = 6) :=
  cls_eq' ⟨t, ht⟩ ⟨t', ht'⟩ h

lemma reg_injOn {k : ℕ} (hk : 1 ≤ k) : Set.InjOn (regOf k) (idx k) := by
  intro q hq q' hq' heq
  have hm := reg_mod hk hq
  have hm' := reg_mod hk hq'
  obtain ⟨t, j⟩ := q
  obtain ⟨t', j'⟩ := q'
  simp only [idx, mem_coe, mem_filter, mem_product, mem_range] at hq hq'
  obtain ⟨⟨ht, _⟩, hv⟩ := hq
  obtain ⟨⟨ht', _⟩, hv'⟩ := hq'
  simp only at ht ht' hv hv' hm hm'
  have hc : cls t = cls t' := by rw [← hm, ← hm', heq]
  have hV := Vr_eq k
  have hTk := T_pos hk
  rcases cls_eq t ht t' ht' hc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases t <;> simp only [valid, regOf] at hv hv' heq <;>
      simp only [Prod.mk.injEq, true_and] <;>
      first
      | omega
      | exact T_inj.1 heq
      | exact T_inj.1 (by omega)
      | (have := T_inj.1 (by omega : T (j + 1) = T (j' + 1)); omega)
  · simp only [valid, regOf] at hv heq
    exact absurd heq (T_strictMono (by omega)).ne
  · simp only [valid, regOf] at hv' heq
    exact absurd heq.symm (T_strictMono (by omega)).ne
  · simp only [valid, regOf] at hv heq
    have := T_strictMono (show j < k by omega); omega
  · simp only [valid, regOf] at hv' heq
    have := T_strictMono (show j' < k by omega); omega
  · simp only [valid, regOf] at hv heq
    have := T_strictMono (show j < k by omega); omega
  · simp only [valid, regOf] at hv' heq
    have := T_strictMono (show j' < k by omega); omega
  · simp only [valid, regOf] at hv heq
    have := T_mono (show j ≤ k by omega); omega
  · simp only [valid, regOf] at hv' heq
    have := T_mono (show j' ≤ k by omega); omega
  · simp only [valid, regOf] at hv heq
    have := T_mono (show j ≤ k by omega); omega
  · simp only [valid, regOf] at hv' heq
    have := T_mono (show j' ≤ k by omega); omega

/-! ### Counting -/

/-- Number of states contributed by all rows with tag `t`. -/
def rowCount (k t : ℕ) : ℕ := ∑ j ∈ range (k + 2), if valid k (t, j) then (fibOf t).card else 0

lemma sum_ite_card {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p] (c : ℕ) :
    ∑ j ∈ s, (if p j then c else 0) = c * (s.filter p).card := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

lemma rowCount_one {k t c : ℕ} (hc : (fibOf t).card = c) (hp : ∀ j, valid k (t, j) ↔ j = 0) :
    rowCount k t = c := by
  rw [rowCount, sum_ite_card, hc]
  have : (range (k + 2)).filter (fun j => valid k (t, j)) = {0} := by
    ext j; simp only [mem_filter, mem_range, mem_singleton, hp]; omega
  rw [this, card_singleton, mul_one]

lemma rowCount_Icc {k t c n : ℕ} (hc : (fibOf t).card = c) (hn : n ≤ k + 1)
    (hp : ∀ j, valid k (t, j) ↔ 1 ≤ j ∧ j ≤ n) : rowCount k t = c * n := by
  rw [rowCount, sum_ite_card, hc]
  have : (range (k + 2)).filter (fun j => valid k (t, j)) = Icc 1 n := by
    ext j; simp only [mem_filter, mem_range, mem_Icc, hp]; omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

lemma rowCount_Ico {k t c : ℕ} (hc : (fibOf t).card = c)
    (hp : ∀ j, valid k (t, j) ↔ 1 ≤ j ∧ j < k) : rowCount k t = c * (k - 1) := by
  rw [rowCount, sum_ite_card, hc]
  have : (range (k + 2)).filter (fun j => valid k (t, j)) = Ico 1 k := by
    ext j; simp only [mem_filter, mem_range, mem_Ico, hp]; omega
  rw [this, Nat.card_Ico]

/-- **Proposition 4.3 (cardinality).** For `k ≥ 1` the certificate has `38k + 50` states. -/
theorem card_certSet {k : ℕ} (hk : 1 ≤ k) : (certSet k).card = 38 * k + 50 := by
  rw [certSet, card_biUnion]
  · have himg : ∀ q ∈ idx k, ((fibOf q.1).image (fun d => (regOf k q, d))).card =
        (fibOf q.1).card := fun q _ =>
      card_image_of_injective _ (fun a b h => by simpa using h)
    rw [sum_congr rfl himg, idx, sum_filter, sum_product]
    change ∑ t ∈ range 17, rowCount k t = _
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [rowCount_one (t := 0) (c := 5) rfl (fun j => by simp [valid]),
      rowCount_one (t := 1) (c := 5) rfl (fun j => by simp [valid]),
      rowCount_Icc (t := 2) (c := 7) (n := k) rfl (by omega) (fun j => by simp [valid]),
      rowCount_one (t := 3) (c := 9) rfl (fun j => by simp [valid]),
      rowCount_Icc (t := 4) (c := 8) (n := k + 1) rfl le_rfl (fun j => by simp [valid]),
      rowCount_Icc (t := 5) (c := 6) (n := k) rfl (by omega) (fun j => by simp [valid]),
      rowCount_Icc (t := 6) (c := 5) (n := k) rfl (by omega) (fun j => by simp [valid]),
      rowCount_Ico (t := 7) (c := 4) rfl (fun j => by simp [valid]),
      rowCount_one (t := 8) (c := 6) rfl (fun j => by simp [valid]),
      rowCount_Ico (t := 9) (c := 4) rfl (fun j => by simp [valid]),
      rowCount_one (t := 10) (c := 6) rfl (fun j => by simp [valid]),
      rowCount_Icc (t := 11) (c := 4) (n := k) rfl (by omega) (fun j => by simp [valid]),
      rowCount_one (t := 12) (c := 2) rfl (fun j => by simp [valid]),
      rowCount_one (t := 13) (c := 2) rfl (fun j => by simp [valid]),
      rowCount_one (t := 14) (c := 5) rfl (fun j => by simp [valid]),
      rowCount_one (t := 15) (c := 6) rfl (fun j => by simp [valid]),
      rowCount_one (t := 16) (c := 4) rfl (fun j => by simp [valid])]
    omega
  · intro q hq q' hq' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    simp only [mem_image] at hp hp'
    obtain ⟨d, _, rfl⟩ := hp
    obtain ⟨d', _, he⟩ := hp'
    simp only [Prod.mk.injEq] at he
    exact hne (reg_injOn hk (mem_coe.2 hq') (mem_coe.2 hq) he.1).symm

/-- **Proposition 4.3**, the set `𝒮_m` of Table 1 has exactly `38k + 50` elements. -/
theorem cert_ncard {k : ℕ} (hk : 1 ≤ k) : {p | Cert k p}.ncard = 38 * k + 50 := by
  have : {p | Cert k p} = (certSet k : Set (ℕ × ℤ)) := by
    ext p; simp [mem_certSet_iff]
  rw [this, Set.ncard_coe_finset, card_certSet hk]

end TernaryQuotients
