import Types
import Polynomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
The finite words and sequences of the elementary proofs represent all of ℤ[X].
Evaluation at 3 and polynomial divisibility are preserved in both directions.
-/
namespace CantorPoly
open Polynomial CantorTwo
noncomputable section

def BinaryPoly (P : ℤ[X]) : Prop := ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

def Representation (n k : ℕ) (P Q : ℤ[X]) : Prop :=
  BinaryPoly P ∧ BinaryPoly Q ∧ Q ≠ 0 ∧ P.eval 3 = (3^n + 3^k - 2) * Q.eval 3

private def word : List ℤ → ℤ[X]
  | [] => 0
  | a :: w => C a + X * word w

private theorem coeff_word (w : List ℤ) (i : ℕ) :
    (word w).coeff i = Cantor289.digit w i := by
  induction w generalizing i with
  | nil => simp [word, Cantor289.digit]
  | cons a w ih =>
    rw [word, coeff_add, coeff_C]
    cases i <;> simp [Cantor289.digit, coeff_X_mul, coeff_X_mul_zero,
      show ∀ j, (word w).coeff j = w[j]?.getD 0 from ih]

private theorem eval_word (w : List ℤ) : (word w).eval 3 = Cantor289.val w := by
  induction w <;> simp_all [word, Cantor289.val]

private def cut (a : Seq) : ℕ → List ℤ
  | 0 => []
  | d+1 => a 0 :: cut (fun i => a (i+1)) d

private theorem eval_cut (a : Seq) (d : ℕ) :
    (word (cut a d)).eval 3 = CantorTwo.eval a d := by
  rw [eval_word]
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp only [cut, Cantor289.val, CantorTwo.eval, ih]

private theorem coeff_cut {a : Seq} {d : ℕ} (h : Stops a d) :
    (word (cut a d)).coeff = a := by
  induction d generalizing a with
  | zero => funext i; simp [cut, word, h i (Nat.zero_le i)]
  | succ d ih =>
    have u := ih (a := fun j => a (j+1)) (fun j hj => h _ (by omega))
    funext i
    rw [cut, word, coeff_add, coeff_C]
    cases i <;> simp [coeff_X_mul, coeff_X_mul_zero, u]

private theorem stops (P : ℤ[X]) : Stops P.coeff (P.natDegree+1) :=
  fun _ hi => coeff_eq_zero_of_natDegree_lt hi

private theorem exists_word (P : ℤ[X]) : ∃ w, word w = P :=
  ⟨_, Polynomial.ext (congrFun (coeff_cut (stops P)))⟩

private theorem eval_coeff {P : ℤ[X]} {d : ℕ} (h : Stops P.coeff d) :
    CantorTwo.eval P.coeff d = P.eval 3 := by
  rw [← eval_cut, Polynomial.ext (congrFun (coeff_cut h))]

private theorem finite (P : ℤ[X]) : FiniteSeq P.coeff := ⟨_, stops P⟩

private theorem exists_poly {a : Seq} (h : FiniteSeq a) : ∃ P : ℤ[X], P.coeff = a := by
  obtain ⟨_, hd⟩ := h
  exact ⟨_, coeff_cut hd⟩

private theorem bits (P : ℤ[X]) : BinaryPoly P ↔ Binary P.coeff := by
  unfold BinaryPoly Binary Bit
  exact forall_congr' fun i => by omega

theorem repr_iff (n k : ℕ) (P Q : ℤ[X]) :
    Representation n k P Q ↔ Repr P.coeff Q.coeff n k := by
  have nz : Q ≠ 0 ↔ ∃ i, Q.coeff i ≠ 0 := by
    simp [Ne, Polynomial.ext_iff]
  unfold Representation CantorTwo.Repr
  rw [bits, bits, nz]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e
    have hp : Stops P.coeff (P.natDegree+Q.natDegree+1) := fun i hi => stops P i (by omega)
    have hq : Stops Q.coeff (P.natDegree+Q.natDegree+1) := fun i hi => stops Q i (by omega)
    exact ⟨_, hp, hq, by rw [eval_coeff hp, eval_coeff hq, e]⟩
  · rintro ⟨d,hp,hq,e⟩
    rwa [eval_coeff hp, eval_coeff hq] at e

private theorem interval (f : Seq) (i : ℕ) :
    intervalSum f i = ∑ j ∈ Finset.range (i+1), f j := by
  induction i with
  | zero => simp [intervalSum]
  | succ i ih => rw [intervalSum, Finset.sum_range_succ _ (i+1), ih]

theorem coeff_product (H Q : ℤ[X]) :
    (H*Q).coeff = CantorTwo.mul H.coeff Q.coeff := by
  funext i
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (interval _ _).symm

theorem dvd_iff (P Q : ℤ[X]) : Q ∣ P ↔ Universal P.coeff Q.coeff := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨_, finite H, by rw [mul_comm, coeff_product]⟩
  · rintro ⟨h,f,e⟩
    obtain ⟨H,rfl⟩ := exists_poly f
    rw [← coeff_product] at e
    exact ⟨H, by rw [mul_comm]; exact Polynomial.ext (congrFun e)⟩

private theorem transfer (n k : ℕ) (F : Prop → Prop) :
    (∃ P Q, Representation n k P Q ∧ F (Q ∣ P)) ↔
    (∃ p q, Repr p q n k ∧ F (Universal p q)) := by
  constructor
  · rintro ⟨P,Q,r,h⟩
    exact ⟨_,_,(repr_iff _ _ _ _).mp r, by rwa [← dvd_iff]⟩
  · rintro ⟨p,q,r,h⟩
    obtain ⟨d,hp,hq,_⟩ := r.2.2.2
    obtain ⟨P,rfl⟩ := exists_poly (a:=p) ⟨d,hp⟩
    obtain ⟨Q,rfl⟩ := exists_poly (a:=q) ⟨d,hq⟩
    exact ⟨P,Q,(repr_iff _ _ _ _).mpr r, by rwa [dvd_iff]⟩

/-- Both existence thresholds, with uniqueness of every polynomial quotient. -/
theorem classification {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    ((∃ P Q, Representation n k P Q ∧ Q ∣ P) ↔ 2*k ≤ n) ∧
    ((∃ P Q, Representation n k P Q ∧ ¬ Q ∣ P) ↔ 2 ≤ k) ∧
    ∀ P Q H, Representation n k P Q → P = H*Q → H = 1 - X + X^k + X^n := by
  obtain ⟨u,l,f⟩ := CantorTwo.classification hk hn
  refine ⟨(transfer n k id).trans u, (transfer n k Not).trans l, ?_⟩
  rintro _ Q H r rfl
  have h := f _ _ _ ((repr_iff _ _ _ _).mp r) (finite H) (coeff_product H Q)
  apply Polynomial.ext
  intro i
  rw [h]
  simp only [G, mono, coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow, show (1:ℕ) = i ↔ i = 1 from eq_comm]

private theorem pad_shift (q : List ℤ) (i j k : ℕ) (h : j+k = 5) :
    Cantor289.digit (Cantor289.pad q) (i+j) = (X^k * word q).coeff i := by
  have t : word (Cantor289.pad q) = X^5 * word q := by
    simp [Cantor289.pad, word, pow_succ, mul_assoc]
  rw [← coeff_word, t, ← h, pow_add, mul_assoc, coeff_X_pow_mul]

private theorem binary_word {w : List ℤ} (h : BinaryPoly (word w)) :
    Cantor289.Binary w := by
  intro i
  rw [← coeff_word]
  exact (bits _).mp h i

/-- All binary polynomial representations of 289 lift to this identity in ℤ[X]. -/
theorem universal289 {P Q : ℤ[X]} (hp : BinaryPoly P) (hq : BinaryPoly Q)
    (e : P.eval 3 = 289 * Q.eval 3) : P = (1 - X^2 - X^3 + X^4 + X^5) * Q := by
  obtain ⟨p,rfl⟩ := exists_word P
  obtain ⟨q,rfl⟩ := exists_word Q
  rw [eval_word,eval_word] at e
  apply Polynomial.ext
  intro i
  have z := pad_shift q i 0 5 rfl
  rw [Nat.add_zero] at z
  rw [coeff_word, Cantor289.universal289 _ _ (binary_word hp) (binary_word hq) e,
    Cantor289.hCoeff, ← coeff_word q i, pad_shift q i 3 2 rfl,
    pad_shift q i 2 3 rfl, pad_shift q i 1 4 rfl,
    z]
  simp only [add_mul, sub_mul, one_mul, coeff_add, coeff_sub]

end
end CantorPoly
