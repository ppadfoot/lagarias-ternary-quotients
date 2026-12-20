import MetricDimension
import Mathlib.NumberTheory.Padics.RingHoms

/-!
Identify the preceding symbolic metric with the ordinary metric on
Mathlib's 3-adic integers. The Cantor set below is defined by the
actual residues modulo 3^n. No formal correspondence to digit strings
is assumed.
-/
noncomputable section
namespace Cantor.Walk
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PadicInt

/-- 3-adic integers whose ordinary residues have only ternary digits 0,1. -/
def sigma3 : Set ℤ_[3] := {x | ∀ n : ℕ, Word n ((toZModPow n) x).val}

/-- Intersection in the 3-adic integer ring, using ring multiplication. -/
def padicSet (M : ℕ) : Set ℤ_[3] := {x | x ∈ sigma3 ∧ (M:ℤ_[3]) * x ∈ sigma3}

private theorem digit_dvd (u : Stream) (n : ℕ) :
    ((3:ℕ):ℤ)^n ∣ (read u (n+1):ℤ) - (read u n:ℤ) := by
  refine ⟨u n, ?_⟩
  rw [read, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_left]

/-- Evaluation by the compatible sequence of residues. -/
def padicEval (x : Ternary) : ℤ_[3] :=
  ofIntSeq (fun n => (read x.digit n : ℤ))
    (isCauSeq_padicNorm_of_pow_dvd_sub _ 3 (digit_dvd x.digit))

theorem eval_residue (x : Ternary) (n : ℕ) :
    toZModPow n (padicEval x) = (read x.digit n : ZMod (3^n)) := by
  exact (toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (digit_dvd x.digit) n).trans
    (Int.cast_natCast _)

theorem eval_val (x : Ternary) (h : Allowed x.digit) (n : ℕ) :
    (toZModPow n (padicEval x)).val = read x.digit n := by
  rw [eval_residue, ZMod.val_natCast_of_lt (read_bound h n)]

private theorem residues (x : ℤ_[3]) (n : ℕ) :
    (toZModPow (n+1) x).val % 3^n = (toZModPow n x).val := by
  have e := cast_toZModPow n (n+1) (by omega) x
  rw [ZMod.cast_eq_val] at e
  exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val e)

theorem ternary_expansion {x : ℤ_[3]} (h : x ∈ sigma3) :
    ∃ t : Ternary, Allowed t.digit ∧ padicEval t = x := by
  let v : ℕ → ℕ := fun n => (toZModPow n x).val
  let t : Ternary := ⟨fun n => v (n+1) / 3^n⟩
  have eq (n : ℕ) : read t.digit n = v n := by
    induction n with
    | zero =>
      have lt : v 0 < 3^0 := ZMod.val_lt _
      rw [read]; omega
    | succ n ih =>
      rw [read,ih]
      change v n + 3^n*(v (n+1)/3^n) = v (n+1)
      have e : v (n+1) % 3^n = v n := residues x n
      rw [← e]
      exact Nat.mod_add_div _ _
  refine ⟨t,?_,ext_of_toZModPow.mp ?_⟩
  · intro n
    change v (n+1) / 3^n ≤ 1
    have bd : 2 * v (n+1) < 3^(n+1) := word_bound (h _)
    rw [Nat.pow_succ] at bd
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
  · intro n
    rw [eval_residue,eq]
    exact ZMod.natCast_zmod_val _

theorem eval_sigma (t : Ternary) (h : Allowed t.digit) : padicEval t ∈ sigma3 := by
  intro n
  rw [eval_val t h]
  exact read_word h n

private theorem residue_product (M : ℕ) (u : Ternary) (n : ℕ) :
    (toZModPow n ((M:ℤ_[3]) * padicEval u)).val = M * read u.digit n % (3^n) := by
  rw [map_mul,map_natCast,eval_residue,← Nat.cast_mul,ZMod.val_natCast]

theorem padic_image (M : ℕ) : padicEval '' Cset M = padicSet M := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,h0,h1,prod⟩ := hu
    refine ⟨eval_sigma u h0,?_⟩
    intro n
    rw [residue_product,prod n]
    exact read_word h1 n
  · rintro ⟨hx,hy⟩
    obtain ⟨u,h0,rfl⟩ := ternary_expansion hx
    obtain ⟨v,h1,prod⟩ := ternary_expansion hy
    refine ⟨u,⟨v.digit,h0,h1,?_⟩,rfl⟩
    intro n
    rw [← residue_product, ← prod, eval_val v h1]

private theorem same_initial {u v : Stream} {n : ℕ} (h : ∀ i, i < n → u i = v i) :
    read u n = read v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [read,read,ih (fun j hj => h j (by omega)),h n (by omega)]

private theorem eval_threshold (x y : Ternary) (hx : Allowed x.digit) (hy : Allowed y.digit)
    (n : ℕ) :
    ‖padicEval x - padicEval y‖ ≤ ((3:ℕ):ℝ)^(-(n:ℤ)) ↔ read x.digit n = read y.digit n := by
  rw [norm_le_pow_iff_mem_span_pow (p:=3), ← ker_toZModPow, RingHom.mem_ker, map_sub,
      sub_eq_zero,← (ZMod.val_injective _).eq_iff,eval_val _ hx,eval_val _ hy]

theorem padic_dist (x y : Ternary) (hx : Allowed x.digit) (hy : Allowed y.digit) :
    dist (padicEval x) (padicEval y) = dist x y := by
  by_cases e : x.digit = y.digit
  · rw [Ternary.ext e,dist_self,dist_self]
  let i := PiNat.firstDiff x.digit y.digit
  have pre : ∀ j, j < i → x.digit j = y.digit j := fun _ h => PiNat.apply_eq_of_lt_firstDiff h
  have ne : x.digit i ≠ y.digit i := PiNat.apply_firstDiff_ne e
  rw [Ternary.dist_split pre ne, dist_eq_norm]
  have eq : (1/3:ℝ)^i = ((3:ℕ):ℝ)^(-(i:ℤ)) := by simp
  rw [eq]
  refine le_antisymm ((eval_threshold x y hx hy i).mpr (same_initial pre)) ?_
  apply le_of_not_gt
  intro lt
  have z := (norm_lt_pow_iff_norm_le_pow_sub_one (padicEval x - padicEval y) (-(i:ℤ))).mp lt
  rw [show -(i:ℤ)-1 = -((i+1:ℕ):ℤ) by omega] at z
  exact ne (read_ext hx hy ((eval_threshold x y hx hy (i+1)).mp z) i (by omega))

theorem padic_isometry {M : ℕ} {S : Set Ternary} (h : S ⊆ Cset M) :
    Isometry (fun x : ↥S => padicEval x.val) := by
  intro x y
  obtain ⟨_,hx,_⟩ := h x.property
  obtain ⟨_,hy,_⟩ := h y.property
  rw [edist_dist,edist_dist,padic_dist _ _ hx hy]
  rfl

theorem padic_image_dimH {M : ℕ} {S : Set Ternary} (h : S ⊆ Cset M) :
    dimH (padicEval '' S) = dimH S := by
  have e := (padic_isometry h).dimH_image univ
  have eq := (isometry_subtype_coe (s:=S)).dimH_image univ
  rw [image_univ,Subtype.range_coe] at eq
  change dimH ((padicEval ∘ Subtype.val) '' (univ : Set ↥S)) = _ at e
  rw [image_comp,image_univ,Subtype.range_coe] at e
  exact e.trans eq.symm

theorem padic_dimH (M : ℕ) : dimH (padicSet M) = dimH (Cset M) := by
  rw [← padic_image]
  exact padic_image_dimH (M:=M) (Subset.refl _)

theorem padic_positive_iff_content {M : ℕ} (hm : 0 < M) :
    0 < dimH (padicSet M) ↔ PositiveContent M := by
  rw [padic_dimH]
  exact positive_iff_content hm

end Cantor.Walk
