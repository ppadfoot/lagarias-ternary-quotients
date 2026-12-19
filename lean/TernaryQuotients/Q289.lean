/-
# A common polynomial quotient at 289 (Section 7): Theorem 7.1

Every finite representation `P(3) = 289 Q(3)` with `0,1` polynomials satisfies
`P = h Q` for `h = 1 - t² - t³ + t⁴ + t⁵`.

The proof follows the paper: the carries of a representation form a path of the multiplication
graph from `0` back to `0` (formula (2.4)); a closed carry certificate (Table 4) keeps every
returning path inside `S`, and the polynomial potentials of Table 4 telescope along the path
(Lemma 7.2).
-/
import TernaryQuotients.Polynomials

namespace TernaryQuotients

open Polynomial Finset

/-- A transition `c → c'` of the multiplication graph of `M` with input `a` and output `b`:
`M a + c = b + 3 c'` (formula (5.1)). -/
def IsEdge (M : ℕ) (c c' a b : ℤ) : Prop :=
  (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c + (M : ℤ) * a = b + 3 * c'

lemma coeff_iterate_divX (P : ℤ[X]) (r n : ℕ) : ((divX)^[r] P).coeff n = P.coeff (n + r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; ring

lemma eval_iterate_divX (P : ℤ[X]) (r : ℕ) :
    ((divX)^[r] P).eval 3 = P.coeff r + 3 * ((divX)^[r + 1] P).eval 3 := by
  have e := congrArg (eval 3) (divX_mul_X_add ((divX)^[r] P))
  simp only [eval_add, eval_mul, eval_X, eval_C] at e
  rw [Function.iterate_succ_apply']
  have hc := coeff_iterate_divX P r 0
  rw [zero_add] at hc
  rw [hc] at e
  linarith

lemma iterate_divX_eq_zero (P : ℤ[X]) {r : ℕ} (hr : P.natDegree < r) : (divX)^[r] P = 0 := by
  ext n
  rw [coeff_iterate_divX, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma sum_C_coeff_mul_X_pow (P : ℤ[X]) {R : ℕ} (hR : P.natDegree < R) :
    ∑ r ∈ range R, C (P.coeff r) * X ^ r = P := by
  conv_rhs => rw [as_sum_range' P R hR]
  exact sum_congr rfl (fun i _ => C_mul_X_pow_eq_monomial)

/-- **Lemma 7.2 (polynomial potential certificate).** Suppose `S` contains every state on every
path from `0` back to `0`, and the potentials `H_c` (`c ∈ S`) satisfy `H_0 = 0` and
`t H_{c'} = H_c + a h - b` on every transition `c →(a,b) c'` inside `S`. Then every finite
witness satisfies `P = h Q`. -/
theorem potential_certificate (M : ℕ) (h : ℤ[X]) (S : Set ℤ) (H : ℤ → ℤ[X]) (hH0 : H 0 = 0)
    (hS : ∀ (R : ℕ) (c a b : ℕ → ℤ), c 0 = 0 → c R = 0 →
      (∀ r < R, IsEdge M (c r) (c (r + 1)) (a r) (b r)) → ∀ r ≤ R, c r ∈ S)
    (hpot : ∀ c c' a b, c ∈ S → c' ∈ S → IsEdge M c c' a b → X * H c' = H c + C a * h - C b)
    {P Q : ℤ[X]} (hP : IsDigitPoly P) (hQ : IsDigitPoly Q) (he : P.eval 3 = (M : ℤ) * Q.eval 3) :
    P = h * Q := by
  -- the carries of the representation
  set c : ℕ → ℤ := fun r => ((divX)^[r] P).eval 3 - (M : ℤ) * ((divX)^[r] Q).eval 3 with hc
  set R := max P.natDegree Q.natDegree + 1
  have hc0 : c 0 = 0 := by simp [hc, he]
  have hcR : c R = 0 := by
    simp only [hc]
    rw [iterate_divX_eq_zero P (by omega), iterate_divX_eq_zero Q (by omega)]; simp
  have hedge : ∀ r, IsEdge M (c r) (c (r + 1)) (Q.coeff r) (P.coeff r) := by
    intro r
    refine ⟨hQ r, hP r, ?_⟩
    simp only [hc]
    rw [eval_iterate_divX P r, eval_iterate_divX Q r]
    ring
  have hmem := hS R c (fun r => Q.coeff r) (fun r => P.coeff r) hc0 hcR (fun r _ => hedge r)
  -- telescoping
  have htel : ∑ r ∈ range R, (X ^ (r + 1) * H (c (r + 1)) - X ^ r * H (c r)) =
      ∑ r ∈ range R, (C (Q.coeff r) * X ^ r * h - C (P.coeff r) * X ^ r) := by
    refine sum_congr rfl (fun r hr => ?_)
    have := hpot _ _ _ _ (hmem r (by simp at hr; omega)) (hmem (r + 1) (by simp at hr; omega))
      (hedge r)
    rw [pow_succ, mul_assoc, this]; ring
  rw [sum_range_sub (fun r => X ^ r * H (c r)), hcR, hc0, hH0, sum_sub_distrib, ← sum_mul,
    sum_C_coeff_mul_X_pow Q (by omega), sum_C_coeff_mul_X_pow P (by omega)] at htel
  simp at htel
  linear_combination htel

/-! ## The certificate of Table 4 -/

/-- The carries carrying potentials. -/
def S289 : Finset ℤ :=
  {0, 1, 4, 11, 12, 32, 33, 37, 44, 48, 96, 100, 107, 111, 112, 132, 133, 140, 143, 144}

/-- The closed set of carries that can never return to `0`. -/
def D289 : Finset ℤ := {5, 14, 15, 16, 43, 46, 98, 101, 128, 129, 130, 139}

/-- `h(t) = 1 - t² - t³ + t⁴ + t⁵`. -/
noncomputable def h289 : ℤ[X] := 1 - X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5

/-- The potentials `H_c` of Table 4. -/
noncomputable def H289 (c : ℤ) : ℤ[X] :=
  if c = 1 then 1 else
  if c = 4 then 1 + X else
  if c = 11 then -1 + X + X ^ 2 else
  if c = 12 then X + X ^ 2 else
  if c = 32 then -1 - X + X ^ 2 + X ^ 3 else
  if c = 33 then -X + X ^ 2 + X ^ 3 else
  if c = 37 then 1 + X ^ 2 + X ^ 3 else
  if c = 44 then -1 + 2 * X ^ 2 + X ^ 3 else
  if c = 48 then X + 2 * X ^ 2 + X ^ 3 else
  if c = 96 then -X - X ^ 2 + X ^ 3 + X ^ 4 else
  if c = 100 then 1 - X ^ 2 + X ^ 3 + X ^ 4 else
  if c = 107 then -1 + X ^ 3 + X ^ 4 else
  if c = 111 then X + X ^ 3 + X ^ 4 else
  if c = 112 then 1 + X + X ^ 3 + X ^ 4 else
  if c = 132 then -X + 2 * X ^ 3 + X ^ 4 else
  if c = 133 then 1 - X + 2 * X ^ 3 + X ^ 4 else
  if c = 140 then -1 - X + X ^ 2 + 2 * X ^ 3 + X ^ 4 else
  if c = 143 then -1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 else
  if c = 144 then X ^ 2 + 2 * X ^ 3 + X ^ 4 else 0

/-- All 42 edges out of `S ∪ D` stay in `S ∪ D`. -/
lemma closed_SD : ∀ c ∈ S289 ∪ D289, ∀ a ∈ ({0, 1} : Finset ℤ), ∀ b ∈ ({0, 1} : Finset ℤ),
    (c + 289 * a - b) % 3 = 0 → (c + 289 * a - b) / 3 ∈ S289 ∪ D289 := by decide

/-- Every transition out of `D` stays in `D`. -/
lemma closed_D : ∀ c ∈ D289, ∀ a ∈ ({0, 1} : Finset ℤ), ∀ b ∈ ({0, 1} : Finset ℤ),
    (c + 289 * a - b) % 3 = 0 → (c + 289 * a - b) / 3 ∈ D289 := by decide

lemma zero_not_mem_D289 : (0 : ℤ) ∉ D289 := by decide

lemma edge_target {M : ℕ} {c c' a b : ℤ} (h : IsEdge M c c' a b) :
    (c + M * a - b) % 3 = 0 ∧ c' = (c + M * a - b) / 3 := by
  obtain ⟨-, -, h⟩ := h
  constructor <;> omega

lemma ab_mem {a : ℤ} (h : a = 0 ∨ a = 1) : a ∈ ({0, 1} : Finset ℤ) := by
  rcases h with rfl | rfl <;> simp

/-- Every returning path of the multiplication graph of `289` stays in `S`. -/
lemma returning_paths_in_S : ∀ (R : ℕ) (c a b : ℕ → ℤ), c 0 = 0 → c R = 0 →
    (∀ r < R, IsEdge 289 (c r) (c (r + 1)) (a r) (b r)) → ∀ r ≤ R, c r ∈ (S289 : Set ℤ) := by
  intro R c a b h0 hR hp
  have hSD : ∀ r ≤ R, c r ∈ S289 ∪ D289 := by
    intro r hr
    induction r with
    | zero => rw [h0]; decide
    | succ r ih =>
      obtain ⟨h1, h2⟩ := edge_target (hp r (by omega))
      rw [h2]
      exact closed_SD _ (ih (by omega)) _ (ab_mem (hp r (by omega)).1) _
        (ab_mem (hp r (by omega)).2.1) (by exact_mod_cast h1)
  intro r hr
  have hD : c r ∈ D289 → ∀ t, r + t ≤ R → c (r + t) ∈ D289 := by
    intro hr' t ht
    induction t with
    | zero => simpa using hr'
    | succ t ih =>
      obtain ⟨h1, h2⟩ := edge_target (hp (r + t) (by omega))
      rw [← add_assoc, h2]
      exact closed_D _ (ih (by omega)) _ (ab_mem (hp (r + t) (by omega)).1) _
        (ab_mem (hp (r + t) (by omega)).2.1) (by exact_mod_cast h1)
  rcases mem_union.1 (hSD r hr) with h | h
  · exact h
  · exfalso
    have := hD h (R - r) (by omega)
    rw [show r + (R - r) = R by omega, hR] at this
    exact zero_not_mem_D289 this

/-- The potential identity on each of the 26 edges with both ends in `S`. -/
lemma potential_edges : ∀ c c' a b : ℤ, c ∈ (S289 : Set ℤ) → c' ∈ (S289 : Set ℤ) →
    IsEdge 289 c c' a b → X * H289 c' = H289 c + C a * h289 - C b := by
  intro c c' a b hc hc' he
  obtain ⟨ha, hb, hcc⟩ := he
  have e : c' = (c + 289 * a - b) / 3 := by omega
  subst e
  simp only [S289, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hc'
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · first
    | (exfalso; omega)
    | ((norm_num [H289, h289] <;> ring_nf) <;> done)
    | (norm_num at hc'; done)

/-- **Theorem 7.1.** For all nonzero `0,1` polynomials, `P(3) = 289 Q(3) ⟹ P = h Q`. -/
theorem rep_289 {P Q : ℤ[X]} (hP : IsDigitPoly P) (hQ : IsDigitPoly Q)
    (he : P.eval 3 = 289 * Q.eval 3) : P = h289 * Q :=
  potential_certificate 289 h289 S289 H289 (by simp [H289]) returning_paths_in_S
    potential_edges hP hQ (by exact_mod_cast he)

/-- `h(3) = 289`. -/
lemma h289_eval : h289.eval 3 = 289 := by norm_num [h289]

/-- Every finite representation of `289` is universal. -/
theorem rep_289_universal {P Q : ℤ[X]} (hr : IsRep 289 P Q) : IsUniversal 289 P Q :=
  ⟨hr, ⟨h289, by rw [rep_289 hr.1 hr.2.1 (by exact_mod_cast hr.2.2.2.2)]; ring⟩⟩

/-- There is no local representation of `289`. -/
theorem no_local_289 : ¬ ∃ P Q, IsLocal 289 P Q :=
  fun ⟨_, _, hr, hnd⟩ => hnd (rep_289_universal hr).2

/-- The explicit instance (7.4): `289 · 280 = 80920`. -/
theorem rep_289_example :
    (1 - X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) * (1 + X ^ 2 + X ^ 3 + X ^ 5) =
      1 + X ^ 7 + X ^ 9 + X ^ 10 ∧ 289 * 280 = 80920 := ⟨by ring, by norm_num⟩

end TernaryQuotients
