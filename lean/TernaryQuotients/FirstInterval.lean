/-
# Balance in the multiplication graph (Section 2): Theorem 1.2

For `Q = 3^k ≤ M < 3^{k+1}/2` we prove `M ∈ 𝒱 ↔ ℓ₃(M) = 1`, with a witness
`N ≡ 1 (mod 3)`, `N < 3^{2^k - 1}` when `k ≥ 1`.

Throughout the graph section we write `k = n + 1`, `Q = 3^{n+1}` and `Q₃ = Q/3 = 3^n`.
A state `(d, c)` consists of the *word* `d ∈ 𝒟_k` (the last `k` input digits, oldest in
the units position) and the *carry* `c`.
-/
import TernaryQuotients.Range

namespace TernaryQuotients

open Finset

/-! ## Words of length `k` -/

/-- `𝒟_k`: members of `𝒟` below `3^k`. -/
def Dk (k : ℕ) : Finset ℕ := (range (3 ^ k)).filter (· ∈ D)

lemma mem_Dk {k n : ℕ} : n ∈ Dk k ↔ n < 3 ^ k ∧ n ∈ D := by simp [Dk]

lemma fiber_low {k x : ℕ} (hx : x ∈ Dk k) :
    (Dk (k + 1)).filter (fun y => y / 3 = x) = {3 * x, 3 * x + 1} := by
  rw [mem_Dk] at hx
  ext y
  simp only [mem_filter, mem_Dk, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨-, hy⟩, rfl⟩
    have := mod_three_le_one_of_mem_D hy; omega
  · rintro (rfl | rfl)
    · refine ⟨⟨by rw [pow_succ]; omega, mem_D_three_mul.2 hx.2⟩, by omega⟩
    · refine ⟨⟨by rw [pow_succ]; omega, ?_⟩, by omega⟩
      rw [mem_D_iff]; refine ⟨by omega, ?_⟩
      have : (3 * x + 1) / 3 = x := by omega
      rw [this]; exact hx.2

lemma fiber_high {k x : ℕ} (hx : x ∈ Dk k) :
    (Dk (k + 1)).filter (fun y => y % 3 ^ k = x) = {x, x + 3 ^ k} := by
  rw [mem_Dk] at hx
  ext y
  simp only [mem_filter, mem_Dk, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hy1, hy⟩, rfl⟩
    have hq : y / 3 ^ k ∈ D := div_pow_mem_D k hy
    have hq3 : y / 3 ^ k < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hy1; linarith
    have hq1 : y / 3 ^ k ≤ 1 := by
      have := mod_three_le_one_of_mem_D hq; omega
    have := Nat.div_add_mod y (3 ^ k)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq1 with h | h <;> rw [h] at this
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · exact ⟨⟨by rw [pow_succ]; omega, hx.2⟩, Nat.mod_eq_of_lt hx.1⟩
    · refine ⟨⟨by rw [pow_succ]; omega, ?_⟩, by simp [Nat.mod_eq_of_lt hx.1]⟩
      have := concat_mem_D k hx.2 hx.1 one_mem_D
      simpa using this

lemma card_Dk (k : ℕ) : (Dk k).card = 2 ^ k := by
  induction k with
  | zero =>
    have : Dk 0 = {0} := by
      ext n
      simp only [mem_Dk, pow_zero, Nat.lt_one_iff, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ zero_mem_D⟩⟩
    simp [this]
  | succ k ih =>
    rw [card_eq_sum_card_fiberwise (f := fun y => y / 3) (t := Dk k)]
    · rw [sum_congr rfl (fun x hx => by rw [fiber_low hx])]
      rw [sum_congr rfl (fun x _ => card_pair (by omega : 3 * x ≠ 3 * x + 1))]
      simp [ih, pow_succ]
    · intro y hy
      rw [mem_coe, mem_Dk] at hy ⊢
      refine ⟨?_, div_three_mem_D hy.2⟩
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hy; exact hy.1

lemma card_inter_pair (S : Finset ℕ) {a b : ℕ} (hab : a ≠ b) :
    (S ∩ {a, b}).card = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
  rw [inter_comm, ← filter_mem_eq_inter, filter_insert, filter_singleton]
  split_ifs with h1 h2 h2 <;> simp [hab, h1, h2]

/-- Splitting by the low digit. -/
lemma sum_low {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Dk (k + 1)) :
    ∑ x ∈ Dk k, (S ∩ {3 * x, 3 * x + 1}).card = S.card := by
  rw [card_eq_sum_card_fiberwise (f := fun y => y / 3) (t := Dk k)]
  · refine sum_congr rfl (fun x hx => ?_)
    rw [← fiber_low hx]; congr 1; ext y; simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hS h1, h3⟩
  · intro y hy
    have hy := mem_Dk.1 (hS hy)
    rw [mem_coe, mem_Dk]
    refine ⟨?_, div_three_mem_D hy.2⟩
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hy; exact hy.1

/-- Splitting by the high digit. -/
lemma sum_high {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Dk (k + 1)) :
    ∑ x ∈ Dk k, (S ∩ {x, x + 3 ^ k}).card = S.card := by
  rw [card_eq_sum_card_fiberwise (f := fun y => y % 3 ^ k) (t := Dk k)]
  · refine sum_congr rfl (fun x hx => ?_)
    rw [← fiber_high hx]; congr 1; ext y; simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hS h1, h3⟩
  · intro y hy
    have hy := mem_Dk.1 (hS hy)
    rw [mem_coe, mem_Dk]
    exact ⟨Nat.mod_lt _ (by positivity), mod_pow_mem_D k hy.2⟩

/-! ## The multiplication graph with a word coordinate -/

section Graph

variable (M Q₃ : ℕ)

/-- Formula (2.2): on input `a`, the state `(d, c)` moves to `(⌊d/3⌋ + a Q/3, (c + Ma - b)/3)`,
where the output digit is `b = (c + Ma) mod 3`. -/
def trans (s : ℕ × ℕ) (a : ℕ) : ℕ × ℕ := (s.1 / 3 + a * Q₃, (s.2 + M * a) / 3)

/-- The admissible successors of a state: the output digit `b` must lie in `{0, 1}`. -/
def succs (s : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (({0, 1} : Finset ℕ).filter (fun a => (s.2 + M * a) % 3 ≤ 1)).image (trans M Q₃ s)

/-- The state `v_* = (Q/3, (M-1)/3)` reached by the prescribed first edge `a = b = 1`. -/
def vstar : ℕ × ℕ := (Q₃, M / 3)

/-- `R i`: the states reached in between one and `i` steps, starting with the prescribed edge. -/
def R : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | i + 1 => insert (vstar M Q₃) ((R i).biUnion (succs M Q₃))

/-- `P i`: the projection of `R i` onto the word coordinate. -/
def P (i : ℕ) : Finset ℕ := (R M Q₃ i).image Prod.fst

lemma R_succ (i : ℕ) : R M Q₃ (i + 1) = insert (vstar M Q₃) ((R M Q₃ i).biUnion (succs M Q₃)) :=
  rfl

lemma R_subset_succ (i : ℕ) : R M Q₃ i ⊆ R M Q₃ (i + 1) := by
  induction i with
  | zero => simp [R]
  | succ i ih =>
    rw [R_succ, R_succ]
    exact insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _ ih)

lemma R_mono {i j : ℕ} (h : i ≤ j) : R M Q₃ i ⊆ R M Q₃ j :=
  monotone_nat_of_le_succ (fun i => R_subset_succ M Q₃ i) h

lemma P_mono {i j : ℕ} (h : i ≤ j) : P M Q₃ i ⊆ P M Q₃ j :=
  image_subset_image (R_mono M Q₃ h)

lemma vstar_mem {i : ℕ} (hi : 1 ≤ i) : vstar M Q₃ ∈ R M Q₃ i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [R_succ]; exact mem_insert_self _ _

lemma mem_succs {s t : ℕ × ℕ} :
    t ∈ succs M Q₃ s ↔ ∃ a, a ≤ 1 ∧ (s.2 + M * a) % 3 ≤ 1 ∧ t = trans M Q₃ s a := by
  simp only [succs, mem_image, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a, ⟨ha | ha, hv⟩, rfl⟩ <;> subst ha <;> exact ⟨_, by norm_num, hv, rfl⟩
  · rintro ⟨a, ha, hv, rfl⟩
    exact ⟨a, ⟨by omega, hv⟩, rfl⟩

lemma trans_mem {i : ℕ} {s : ℕ × ℕ} (hs : s ∈ R M Q₃ i) {a : ℕ} (ha : a ≤ 1)
    (hv : (s.2 + M * a) % 3 ≤ 1) : trans M Q₃ s a ∈ R M Q₃ (i + 1) := by
  rw [R_succ]; refine mem_insert_of_mem (mem_biUnion.2 ⟨s, hs, ?_⟩)
  exact (mem_succs M Q₃).2 ⟨a, ha, hv, rfl⟩

lemma mem_R_succ {i : ℕ} {t : ℕ × ℕ} (ht : t ∈ R M Q₃ (i + 1)) :
    t = vstar M Q₃ ∨ ∃ s ∈ R M Q₃ i, ∃ a, a ≤ 1 ∧ (s.2 + M * a) % 3 ≤ 1 ∧ t = trans M Q₃ s a := by
  rw [R_succ, mem_insert, mem_biUnion] at ht
  rcases ht with h | ⟨s, hs, ht⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, hs, (mem_succs M Q₃).1 ht⟩

/-- From every state some input digit is admissible (formula (2.3)). -/
lemma exists_admissible (M : ℕ) (hM : M % 3 = 1) (c : ℕ) : ∃ a, a ≤ 1 ∧ (c + M * a) % 3 ≤ 1 := by
  rcases (by omega : c % 3 ≤ 1 ∨ c % 3 = 2) with h | h
  · exact ⟨0, by norm_num, by simpa using h⟩
  · exact ⟨1, le_rfl, by rw [mul_one]; omega⟩

end Graph

/-! ## Invariants of the reachable states -/

section Invariants

variable {n M : ℕ} (hM1 : 3 ^ (n + 1) < M) (hM2 : 2 * M < 3 * 3 ^ (n + 1)) (hM3 : M % 3 = 1)
include hM1 hM2 hM3

/-- Every reachable word lies in `𝒟_k`. -/
lemma word_mem {i : ℕ} {s : ℕ × ℕ} (hs : s ∈ R M (3 ^ n) i) : s.1 ∈ Dk (n + 1) := by
  induction i generalizing s with
  | zero => simp [R] at hs
  | succ i ih =>
    rcases mem_R_succ _ _ hs with rfl | ⟨s', hs', a, ha, -, rfl⟩
    · rw [mem_Dk]; exact ⟨by simp [vstar, pow_succ], pow_mem_D n⟩
    · have h := mem_Dk.1 (ih hs')
      rw [mem_Dk]
      have h3 : s'.1 / 3 < 3 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h.1
      refine ⟨?_, ?_⟩
      · simp only [trans]; rw [pow_succ]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;> simp <;> omega
      · simp only [trans]
        have := concat_mem_D n (div_three_mem_D h.2) h3
          (show a ∈ D by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
                         exacts [zero_mem_D, one_mem_D])
        simpa [mul_comm] using this

/-- Lemma 2.1 (carry interval): `t d - 1/2 ≤ c ≤ t (d + 1/2)` with `t = M/Q`, in the
integral form `2Md ≤ 2Qc + Q` and `2Qc ≤ M(2d+1)`. -/
lemma window {i : ℕ} {s : ℕ × ℕ} (hs : s ∈ R M (3 ^ n) i) :
    2 * M * s.1 ≤ 2 * 3 ^ (n + 1) * s.2 + 3 ^ (n + 1) ∧
      2 * 3 ^ (n + 1) * s.2 ≤ M * (2 * s.1 + 1) := by
  induction i generalizing s with
  | zero => simp [R] at hs
  | succ i ih =>
    rcases mem_R_succ _ _ hs with rfl | ⟨s', hs', a, ha, hv, rfl⟩
    · simp only [vstar]
      obtain ⟨w, hw⟩ : ∃ w, M = 3 * w + 1 := ⟨M / 3, by omega⟩
      have hw3 : M / 3 = w := by omega
      rw [hw3, hw, pow_succ]
      constructor <;> nlinarith [pow_pos (show (0 : ℕ) < 3 by norm_num) n]
    · obtain ⟨h1, h2⟩ := ih hs'
      have hw := mem_Dk.1 (word_mem hM1 hM2 hM3 hs')
      obtain ⟨d, c⟩ := s'
      simp only [trans] at *
      set Q₃ := 3 ^ n with hQ₃
      have hQ : 3 ^ (n + 1) = 3 * Q₃ := by rw [pow_succ]; ring
      rw [hQ] at h1 h2 ⊢
      have hδ1 : d % 3 ≤ 1 := mod_three_le_one_of_mem_D hw.2
      have hd := Nat.div_add_mod d 3
      have hc := Nat.div_add_mod (c + M * a) 3
      set d₁ := d / 3
      set δ := d % 3
      set c' := (c + M * a) / 3
      set b := (c + M * a) % 3
      have hb : b ≤ 1 := hv
      have e1 : Q₃ * (3 * c' + b) = Q₃ * (c + M * a) := by rw [hc]
      have e2 : M * (3 * d₁ + δ) = M * d := by rw [hd]
      have i1 : Q₃ * b ≤ Q₃ := mul_le_of_le_one_right (Nat.zero_le _) hb
      have i2 : M * δ ≤ M := mul_le_of_le_one_right (Nat.zero_le _) hδ1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
      · constructor <;> nlinarith

/-- Witness data: every reachable state carries an input prefix `A ≡ 1 (mod 3)` and an output
prefix `B` of length `r ≤ i`, both in `𝒟`, with `M A = B + 3^r c` (formula (2.4)). -/
lemma witness_data {i : ℕ} {s : ℕ × ℕ} (hs : s ∈ R M (3 ^ n) i) :
    ∃ A B r, 1 ≤ r ∧ r ≤ i ∧ A % 3 = 1 ∧ A ∈ D ∧ B ∈ D ∧ A < 3 ^ r ∧ B < 3 ^ r ∧
      M * A = B + 3 ^ r * s.2 := by
  induction i generalizing s with
  | zero => simp [R] at hs
  | succ i ih =>
    rcases mem_R_succ _ _ hs with rfl | ⟨s', hs', a, ha, hv, rfl⟩
    · refine ⟨1, 1, 1, le_rfl, by omega, rfl, one_mem_D, one_mem_D, by norm_num, by norm_num, ?_⟩
      simp only [vstar]; omega
    · obtain ⟨A, B, r, hr1, hri, hA3, hAD, hBD, hAr, hBr, hMA⟩ := ih hs'
      have hc := Nat.div_add_mod (s'.2 + M * a) 3
      set b := (s'.2 + M * a) % 3
      have haD : a ∈ D := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl; exacts [zero_mem_D, one_mem_D]
      have hbD : b ∈ D := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show b ≤ 1 from hv) with h | h <;> rw [h]
        exacts [zero_mem_D, one_mem_D]
      refine ⟨A + 3 ^ r * a, B + 3 ^ r * b, r + 1, by omega, by omega, ?_,
        concat_mem_D r hAD hAr haD, concat_mem_D r hBD hBr hbD, ?_, ?_, ?_⟩
      · obtain ⟨u, hu⟩ : 3 ∣ 3 ^ r := dvd_pow_self 3 (by omega)
        rw [hu, mul_assoc, Nat.add_mul_mod_self_left]; exact hA3
      · rw [pow_succ]; have : a ≤ 1 := ha; nlinarith
      · rw [pow_succ]; have : b ≤ 1 := hv; nlinarith
      · simp only [trans]
        calc M * (A + 3 ^ r * a) = M * A + 3 ^ r * (M * a) := by ring
          _ = B + 3 ^ r * (s'.2 + M * a) := by rw [hMA]; ring
          _ = B + 3 ^ r * b + 3 ^ (r + 1) * ((s'.2 + M * a) / 3) := by
              conv_lhs => rw [← hc]
              ring

/-- Formula (2.6): two states over the words `3x` and `3x+1` have carries `c₀ < c₁ ≤ c₀ + 2`. -/
lemma carry_diff {i j : ℕ} {s₀ s₁ : ℕ × ℕ} (h₀ : s₀ ∈ R M (3 ^ n) i) (h₁ : s₁ ∈ R M (3 ^ n) j)
    {x : ℕ} (hx₀ : s₀.1 = 3 * x) (hx₁ : s₁.1 = 3 * x + 1) :
    s₀.2 < s₁.2 ∧ s₁.2 ≤ s₀.2 + 2 := by
  obtain ⟨a₀, b₀⟩ := window hM1 hM2 hM3 h₀
  obtain ⟨a₁, b₁⟩ := window hM1 hM2 hM3 h₁
  rw [hx₀] at a₀ b₀; rw [hx₁] at a₁ b₁
  set Q := 3 ^ (n + 1)
  constructor
  · by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_left (2 * Q) hc
    nlinarith
  · by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_left (2 * Q) (show s₀.2 + 3 ≤ s₁.2 by omega)
    nlinarith

end Invariants

/-! ## Lemma 2.2 (balance) -/

section Balance

variable {n M : ℕ} (hM1 : 3 ^ (n + 1) < M) (hM2 : 2 * M < 3 * 3 ^ (n + 1)) (hM3 : M % 3 = 1)
include hM1 hM2 hM3

lemma P_subset_Dk (i : ℕ) : P M (3 ^ n) i ⊆ Dk (n + 1) := by
  intro d hd
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hd
  exact word_mem hM1 hM2 hM3 hs

/-- If one of the words `3x, 3x+1` is reached, one of `x, x + Q/3` is reached one step later. -/
lemma balance_one {i x : ℕ} (h : 3 * x ∈ P M (3 ^ n) i ∨ 3 * x + 1 ∈ P M (3 ^ n) i) :
    x ∈ P M (3 ^ n) (i + 1) ∨ x + 3 ^ n ∈ P M (3 ^ n) (i + 1) := by
  have key : ∀ s ∈ R M (3 ^ n) i, s.1 / 3 = x →
      x ∈ P M (3 ^ n) (i + 1) ∨ x + 3 ^ n ∈ P M (3 ^ n) (i + 1) := by
    intro s hs hsx
    obtain ⟨a, ha, hv⟩ := exists_admissible M hM3 s.2
    have hm := trans_mem M (3 ^ n) hs ha hv
    have hw : (trans M (3 ^ n) s a).1 = x + a * 3 ^ n := by simp [trans, hsx]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
    · left; exact mem_image.2 ⟨_, hm, by simpa using hw⟩
    · right; exact mem_image.2 ⟨_, hm, by simpa using hw⟩
  rcases h with h | h <;> obtain ⟨s, hs, hsx⟩ := mem_image.1 h <;>
    exact key s hs (by omega)

/-- If both words `3x, 3x+1` are reached, both `x, x + Q/3` are reached one step later. -/
lemma balance_two {i x : ℕ} (h0 : 3 * x ∈ P M (3 ^ n) i) (h1 : 3 * x + 1 ∈ P M (3 ^ n) i) :
    x ∈ P M (3 ^ n) (i + 1) ∧ x + 3 ^ n ∈ P M (3 ^ n) (i + 1) := by
  obtain ⟨s₀, hs₀, hx₀⟩ := mem_image.1 h0
  obtain ⟨s₁, hs₁, hx₁⟩ := mem_image.1 h1
  obtain ⟨hlt, hle⟩ := carry_diff hM1 hM2 hM3 hs₀ hs₁ hx₀ hx₁
  have w : ∀ s ∈ R M (3 ^ n) i, s.1 / 3 = x → ∀ a, a ≤ 1 → (s.2 + M * a) % 3 ≤ 1 →
      x + a * 3 ^ n ∈ P M (3 ^ n) (i + 1) := by
    intro s hs hsx a ha hv
    exact mem_image.2 ⟨_, trans_mem M (3 ^ n) hs ha hv, by simp [trans, hsx]⟩
  have e₀ : s₀.1 / 3 = x := by omega
  have e₁ : s₁.1 / 3 = x := by omega
  have hM : ∀ c, (c + M * 1) % 3 = (c + 1) % 3 := fun c => by omega
  -- two carries at distance one or two have different residues
  rcases (by omega : s₀.2 % 3 = 0 ∨ s₀.2 % 3 = 1 ∨ s₀.2 % 3 = 2) with r | r | r
  · exact ⟨by simpa using w s₀ hs₀ e₀ 0 (by norm_num) (by simp; omega),
      by simpa using w s₀ hs₀ e₀ 1 le_rfl (by rw [hM]; omega)⟩
  · refine ⟨by simpa using w s₀ hs₀ e₀ 0 (by norm_num) (by simp; omega),
      by simpa using w s₁ hs₁ e₁ 1 le_rfl (by rw [hM]; omega)⟩
  · refine ⟨by simpa using w s₁ hs₁ e₁ 0 (by norm_num) (by simp; omega),
      by simpa using w s₀ hs₀ e₀ 1 le_rfl (by rw [hM]; omega)⟩

/-- Lemma 2.2, inequality (2.5). -/
theorem balance {i x : ℕ} :
    (P M (3 ^ n) i ∩ {3 * x, 3 * x + 1}).card ≤ (P M (3 ^ n) (i + 1) ∩ {x, x + 3 ^ n}).card := by
  have hpos : 0 < 3 ^ n := by positivity
  rw [card_inter_pair _ (by omega : 3 * x ≠ 3 * x + 1),
    card_inter_pair _ (by omega : x ≠ x + 3 ^ n)]
  by_cases h0 : 3 * x ∈ P M (3 ^ n) i <;> by_cases h1 : 3 * x + 1 ∈ P M (3 ^ n) i
  · obtain ⟨g0, g1⟩ := balance_two hM1 hM2 hM3 h0 h1
    simp [h0, h1, g0, g1]
  all_goals
    first
    | (simp only [h0, h1, if_false]; omega)
    | (rcases balance_one hM1 hM2 hM3 (i := i) (x := x) (by tauto) with g | g <;>
        simp [h0, h1, g] <;> split_ifs <;> omega)

/-- Lemma 2.2, equality case: if `P_i = P_{i+1}` then (2.5) is an equality for every `x`. -/
theorem balance_eq {i : ℕ} (hP : P M (3 ^ n) i = P M (3 ^ n) (i + 1)) {x : ℕ} (hx : x ∈ Dk n) :
    (P M (3 ^ n) i ∩ {3 * x, 3 * x + 1}).card = (P M (3 ^ n) (i + 1) ∩ {x, x + 3 ^ n}).card := by
  have hsum : ∑ x ∈ Dk n, (P M (3 ^ n) i ∩ {3 * x, 3 * x + 1}).card =
      ∑ x ∈ Dk n, (P M (3 ^ n) (i + 1) ∩ {x, x + 3 ^ n}).card := by
    rw [sum_low (P_subset_Dk hM1 hM2 hM3 i), sum_high (P_subset_Dk hM1 hM2 hM3 (i + 1)), hP]
  exact (sum_eq_sum_iff_of_le (fun x _ => balance hM1 hM2 hM3)).1 hsum x hx

end Balance

/-! ## Proposition 2.3 (forcing a witness) -/

/-- Proposition 2.3: under (2.1), the set `R_L`, `L = 2^k - 1`, contains a state whose carry
belongs to `𝒟`. -/
theorem exists_state_carry_mem_D {n M : ℕ} (hM1 : 3 ^ (n + 1) < M) (hM2 : 2 * M < 3 * 3 ^ (n + 1))
    (hM3 : M % 3 = 1) : ∃ s ∈ R M (3 ^ n) (2 ^ (n + 1) - 1), s.2 ∈ D := by
  set L := 2 ^ (n + 1) - 1 with hL
  set Q₃ := 3 ^ n with hQ₃
  have hQ₃pos : 0 < Q₃ := by positivity
  have hQ : 3 ^ (n + 1) = 3 * Q₃ := by rw [pow_succ]; ring
  have hL1 : 1 ≤ L := by
    have : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_contra hno
  push_neg at hno
  -- Step 1: the word `0` is never reached within `L + 1` steps.
  have h0 : 0 ∉ P M Q₃ (L + 1) := by
    intro h
    obtain ⟨s, hs, hs0⟩ := mem_image.1 h
    rcases mem_R_succ _ _ hs with rfl | ⟨s', hs', a, ha, hv, rfl⟩
    · simp [vstar] at hs0; omega
    · simp only [trans] at hs0
      have ha0 : a = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h | h; · exact h
        · subst h; omega
      subst ha0
      have hd : s'.1 / 3 = 0 := by omega
      have hwD := mem_Dk.1 (word_mem hM1 hM2 hM3 hs')
      have hd1 : s'.1 ≤ 1 := by have := mod_three_le_one_of_mem_D hwD.2; omega
      obtain ⟨-, hw2⟩ := window hM1 hM2 hM3 hs'
      have hc2 : s'.2 ≤ 2 := by
        by_contra hc; push_neg at hc
        have := Nat.mul_le_mul_left (2 * 3 ^ (n + 1)) (show 3 ≤ s'.2 by omega)
        have := Nat.mul_le_mul_left M (show 2 * s'.1 + 1 ≤ 3 by omega)
        nlinarith
      have hc1 : s'.2 ≤ 1 := by simp at hv; omega
      apply hno s' hs'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc1 with h | h <;> rw [h]
      exacts [zero_mem_D, one_mem_D]
  -- Step 2: some projection repeats.
  have hP1 : P M Q₃ 1 = {Q₃} := by simp [P, R, vstar]
  have hcardL : (P M Q₃ (L + 1)).card ≤ L := by
    have hsub : P M Q₃ (L + 1) ⊆ (Dk (n + 1)).erase 0 := by
      intro d hd
      exact mem_erase.2 ⟨fun h => h0 (h ▸ hd), P_subset_Dk hM1 hM2 hM3 _ hd⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_Dk.2 ⟨by positivity, zero_mem_D⟩), card_Dk] at this
    omega
  obtain ⟨i, hi1, hiL, hPi⟩ : ∃ i, 1 ≤ i ∧ i ≤ L ∧ P M Q₃ i = P M Q₃ (i + 1) := by
    by_contra hne
    push_neg at hne
    have : ∀ j, j ≤ L → j + 1 ≤ (P M Q₃ (j + 1)).card := by
      intro j hj
      induction j with
      | zero => simp [hP1]
      | succ j ih =>
        have hlt : P M Q₃ (j + 1) ⊂ P M Q₃ (j + 2) :=
          ssubset_of_subset_of_ne (P_mono M Q₃ (by omega)) (hne (j + 1) (by omega) hj)
        have := card_lt_card hlt
        have := ih (by omega)
        show j + 1 + 1 ≤ (P M Q₃ (j + 2)).card
        omega
    have := this L le_rfl
    omega
  -- Step 3: forced carries over the words `3^j`.
  set Rs := R M Q₃ i
  set Ps := P M Q₃ i
  have hRL : Rs ⊆ R M Q₃ L := R_mono M Q₃ hiL
  have hPL : Ps ⊆ P M Q₃ (L + 1) := P_mono M Q₃ (by omega)
  have hvs : vstar M Q₃ ∈ Rs := vstar_mem M Q₃ hi1
  have hQ₃P : Q₃ ∈ Ps := mem_image.2 ⟨_, hvs, rfl⟩
  have hbal : ∀ x ∈ Dk n,
      (if 3 * x ∈ Ps then 1 else 0) + (if 3 * x + 1 ∈ Ps then 1 else 0) =
      (if x ∈ Ps then 1 else 0) + (if x + Q₃ ∈ Ps then 1 else 0) := by
    intro x hx
    have := balance_eq hM1 hM2 hM3 hPi hx
    rw [card_inter_pair _ (by omega : 3 * x ≠ 3 * x + 1),
      card_inter_pair _ (by omega : x ≠ x + 3 ^ n), ← hPi] at this
    exact this
  -- states other than `v_*` have a predecessor in `R_i`
  have hpred : ∀ t ∈ Rs, t ≠ vstar M Q₃ →
      ∃ s ∈ Rs, ∃ a, a ≤ 1 ∧ (s.2 + M * a) % 3 ≤ 1 ∧ t = trans M Q₃ s a := by
    intro t ht hne
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi1
    rcases mem_R_succ _ _ ht with h | ⟨s, hs, a, ha, hv, rfl⟩
    · exact absurd h hne
    · exact ⟨s, R_subset_succ M Q₃ i' hs, a, ha, hv, rfl⟩
  have claim : ∀ j, j ≤ n → 3 ^ j ∈ Ps ∧ ∀ s ∈ Rs, s.1 = 3 ^ j → 2 * s.2 = 3 * 3 ^ j + 1 := by
    intro j hj
    induction j with
    | zero =>
      -- balance at `x = 0`
      have h00 : (0 : ℕ) ∉ Ps := fun h => h0 (hPL h)
      have := hbal 0 (mem_Dk.2 ⟨by positivity, zero_mem_D⟩)
      simp only [mul_zero, zero_add, h00, if_false, hQ₃P, if_true] at this
      have h1P : (1 : ℕ) ∈ Ps := by by_contra h; simp [h] at this
      refine ⟨by simpa using h1P, fun s hs hs1 => ?_⟩
      simp only [pow_zero] at hs1 ⊢
      obtain ⟨w1, w2⟩ := window hM1 hM2 hM3 hs
      rw [hs1] at w1 w2
      have hc1 : 1 ≤ s.2 := by
        by_contra h; push_neg at h; interval_cases (s.2); simp at w1; omega
      have hc2 : s.2 ≤ 2 := by
        by_contra h; push_neg at h
        have := Nat.mul_le_mul_left (2 * 3 ^ (n + 1)) (show 3 ≤ s.2 by omega)
        nlinarith
      have hc : s.2 ≠ 1 := fun h => hno s (hRL hs) (h ▸ one_mem_D)
      omega
    | succ j ih =>
      obtain ⟨hxP, hxc⟩ := ih (by omega)
      set x := 3 ^ j with hx
      have hxlt : x < Q₃ := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hxD : x ∈ Dk n := mem_Dk.2 ⟨hxlt, pow_mem_D j⟩
      obtain ⟨s, hs, hsx⟩ := mem_image.1 hxP
      have hsc := hxc s hs hsx
      have hne : s ≠ vstar M Q₃ := by
        intro h; rw [h] at hsx; simp [vstar] at hsx; omega
      obtain ⟨s', hs', a, ha, hv, rfl⟩ := hpred s hs hne
      simp only [trans] at hsx hsc
      have ha0 : a = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h | h; · exact h
        · subst h; omega
      subst ha0
      simp only [mul_zero, add_zero, zero_mul] at hsx hsc hv
      have hw := mem_Dk.1 (word_mem hM1 hM2 hM3 hs')
      have hδ := mod_three_le_one_of_mem_D hw.2
      have hd := Nat.div_add_mod s'.1 3
      have hcc := Nat.div_add_mod s'.2 3
      obtain ⟨-, w2⟩ := window hM1 hM2 hM3 hs'
      -- the predecessor is `(3x+1, 3 c_x)`
      have hδb : s'.1 % 3 = 1 ∧ s'.2 % 3 = 0 := by
        have key : 2 * (2 * 3 ^ (n + 1) * s'.2) < 3 * 3 ^ (n + 1) * (2 * s'.1 + 1) := by
          calc 2 * (2 * 3 ^ (n + 1) * s'.2) ≤ 2 * (M * (2 * s'.1 + 1)) := by omega
            _ = (2 * M) * (2 * s'.1 + 1) := by ring
            _ < (3 * 3 ^ (n + 1)) * (2 * s'.1 + 1) :=
                Nat.mul_lt_mul_of_pos_right hM2 (by omega)
        rw [← hd, ← hcc] at key
        rw [hsx] at key
        have hpos : 0 < 3 ^ (n + 1) := by positivity
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hδ with h1 | h1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with h2 | h2 <;>
          rw [h1, h2] at key <;> simp only [h1, h2, true_and, and_true] <;>
          · first | rfl | nlinarith
      obtain ⟨hδ1, hb0⟩ := hδb
      -- both successors of the predecessor are admissible
      have hxQ : x + Q₃ ∈ Ps := by
        rw [hPi]
        refine mem_image.2 ⟨_, trans_mem M Q₃ hs' (a := 1) le_rfl ?_, ?_⟩
        · rw [mul_one]; omega
        · simp [trans, hsx]
      have hx' : x ∈ Ps := hxP
      have h3x := hbal x hxD
      have h3xP : 3 * x ∈ Ps := by
        by_contra h; simp [h, hx', hxQ] at h3x; split_ifs at h3x <;> omega
      refine ⟨by rw [pow_succ, mul_comm]; exact h3xP, fun s'' hs'' hs''1 => ?_⟩
      rw [pow_succ, mul_comm] at hs''1
      -- compare with the predecessor `(3x+1, 3 c_x)`
      have hs'1 : s'.1 = 3 * x + 1 := by rw [← hd, hsx, hδ1]
      obtain ⟨hlt, hle⟩ := carry_diff hM1 hM2 hM3 hs'' hs' hs''1 hs'1
      have hs'2 : s'.2 = 3 * (s'.2 / 3) := by omega
      rcases (by omega : s''.2 + 1 = s'.2 ∨ s''.2 + 2 = s'.2) with h | h
      · rw [pow_succ]; omega
      · exfalso
        apply hno s'' (hRL hs'')
        have : s''.2 = rep (j + 2) := by
          have := two_mul_rep_add_one (j + 2)
          rw [pow_add] at this; rw [← hx] at this
          omega
        rw [this]; exact rep_mem_D _
  -- The contradiction at `x = Q/3`.
  obtain ⟨-, hlast⟩ := claim n le_rfl
  have := hlast (vstar M Q₃) hvs rfl
  simp only [vstar] at this
  rw [hQ] at hM2
  omega

/-- From Proposition 2.3: a witness `N ≡ 1 (mod 3)` with `N < 3^{2^k - 1}`. -/
theorem exists_witness_of_interval {n M : ℕ} (hM1 : 3 ^ (n + 1) < M)
    (hM2 : 2 * M < 3 * 3 ^ (n + 1)) (hM3 : M % 3 = 1) :
    ∃ N, N % 3 = 1 ∧ N < 3 ^ (2 ^ (n + 1) - 1) ∧ N ∈ D ∧ M * N ∈ D := by
  obtain ⟨s, hs, hsD⟩ := exists_state_carry_mem_D hM1 hM2 hM3
  obtain ⟨A, B, r, -, hr, hA3, hAD, hBD, hAr, hBr, hMA⟩ := witness_data hM1 hM2 hM3 hs
  refine ⟨A, hA3, lt_of_lt_of_le hAr (Nat.pow_le_pow_right (by norm_num) hr), hAD, ?_⟩
  rw [hMA]; exact concat_mem_D r hBD hBr hsD

/-! ## Theorem 1.2 -/

/-- **Theorem 1.2 (first interval).** For `3^k ≤ M < 3^{k+1}/2`,
`M ∈ 𝒱 ↔ ℓ₃(M) = 1`. -/
theorem mem_V_iff_low3_of_first_interval {k M : ℕ} (h1 : 3 ^ k ≤ M) (h2 : 2 * M < 3 ^ (k + 1)) :
    M ∈ V ↔ low3 M = 1 := by
  refine ⟨low3_of_mem_V, fun hlow => ?_⟩
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h1
  obtain ⟨v, m, rfl, hm⟩ := exists_pow_mul hM
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [low3_pow_mul hm0, low3_of_mod hm] at hlow
  refine ⟨hM, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨1, by norm_num, one_mem_D, by simpa using pow_mem_D v⟩
  -- reduce to `m` in the interval at scale `k - v`
  have hvk : v ≤ k := by
    by_contra h; push_neg at h
    have : 3 ^ (k + 1) ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) h
    have : 3 ^ v ≤ 3 ^ v * m := Nat.le_mul_of_pos_right _ hm0
    omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hvk
  have e1 : 3 ^ k' ≤ m := by
    rw [pow_add] at h1; exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have e2 : 2 * m < 3 ^ (k' + 1) := by
    have : 3 ^ v * (2 * m) < 3 ^ v * 3 ^ (k' + 1) := by
      rw [← pow_add, ← add_assoc]; linarith
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨n, rfl⟩ : ∃ n, k' = n + 1 := by
    rcases k' with _ | n
    · simp at e1 e2; omega
    · exact ⟨n, rfl⟩
  have e3 : 3 ^ (n + 1) < m := by
    rcases e1.lt_or_eq with h | h; · exact h
    · exfalso; apply hm; rw [← h, pow_succ]; simp
  obtain ⟨N, hN3, -, hND, hmN⟩ := exists_witness_of_interval e3 (by rw [← pow_succ']; linarith)
    (by omega)
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN3)
  exact ⟨N, hN, hND, by rw [mul_assoc]; exact (mem_D_pow_mul v).2 hmN⟩

/-- **Theorem 1.2, second assertion.** For `k ≥ 1` and `M ∈ 𝒱` in the first interval one may
take a witness `N ≡ 1 (mod 3)` with `N < 3^{2^k - 1}`. -/
theorem exists_short_witness_of_first_interval {k M : ℕ} (hk : 1 ≤ k) (h1 : 3 ^ k ≤ M)
    (h2 : 2 * M < 3 ^ (k + 1)) (hV : M ∈ V) :
    ∃ N, N % 3 = 1 ∧ N < 3 ^ (2 ^ k - 1) ∧ N ∈ D ∧ M * N ∈ D := by
  have hlow := low3_of_mem_V hV
  have hM : 0 < M := hV.1
  obtain ⟨v, m, rfl, hm⟩ := exists_pow_mul hM
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [low3_pow_mul hm0, low3_of_mod hm] at hlow
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨1, rfl, ?_, one_mem_D, by simpa using pow_mem_D v⟩
    exact Nat.one_lt_pow (by omega) (by norm_num)
  have hvk : v ≤ k := by
    by_contra h; push_neg at h
    have : 3 ^ (k + 1) ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) h
    have : 3 ^ v ≤ 3 ^ v * m := Nat.le_mul_of_pos_right _ hm0
    omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hvk
  have e1 : 3 ^ k' ≤ m := by
    rw [pow_add] at h1; exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have e2 : 2 * m < 3 ^ (k' + 1) := by
    have : 3 ^ v * (2 * m) < 3 ^ v * 3 ^ (k' + 1) := by
      rw [← pow_add, ← add_assoc]; linarith
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨n, rfl⟩ : ∃ n, k' = n + 1 := by
    rcases k' with _ | n
    · simp at e1 e2; omega
    · exact ⟨n, rfl⟩
  have e3 : 3 ^ (n + 1) < m := by
    rcases e1.lt_or_eq with h | h; · exact h
    · exfalso; apply hm; rw [← h, pow_succ]; simp
  obtain ⟨N, hN3, hNlt, hND, hmN⟩ := exists_witness_of_interval e3
    (by rw [← pow_succ']; linarith) (by omega)
  refine ⟨N, hN3, lt_of_lt_of_le hNlt (Nat.pow_le_pow_right (by norm_num) ?_), hND,
    by rw [mul_assoc]; exact (mem_D_pow_mul v).2 hmN⟩
  have : 2 ^ (n + 1) ≤ 2 ^ (v + (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The example of the introduction: `34 = (1021)₃` has the witness `31 = (1011)₃`. -/
example : (31 : ℕ) ∈ D ∧ 34 * 31 ∈ D ∧ 34 * 31 = 1054 := by decide

end TernaryQuotients
