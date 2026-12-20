import MetricLower
import MetricUpper
import Variable

/-!
The exact Hausdorff measure and dimension of the two-return subsystem,
and the equivalence between positive Hausdorff dimension for the full
intersection and the integer content test. All occurrences of dimH
and hausdorffMeasure use the Mathlib definitions.
-/
noncomputable section
namespace Cantor.Walk
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PrefixTree

variable {l a b M c : ℕ} {s : ℝ≥0} {F : Address → Ternary}

theorem PrefixTree.Code.measure (h : Code F l a b) (hs : Root a b s) :
    μH[(s:ℝ)] (range F) = (rho^l)^(s:ℝ) :=
  le_antisymm (h.upper hs) (h.lower hs)

theorem PrefixTree.Code.dimension (h : Code F l a b) (hs : Root a b s) :
    dimH (range F) = s := by
  apply dimH_of_hausdorffMeasure_ne_zero_ne_top
  · rw [h.measure hs]
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (pow_ne_zero _ rho_pos.ne')) s.coe_nonneg).ne'
  · rw [h.measure hs]
    exact (ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg
      (ENNReal.pow_ne_top (rho_lt.trans ENNReal.one_lt_top).ne)).ne

/-- Two arbitrary positive-length returns, as certified by finite input
and output words, determine a compact set of exact dimension. The entry
length is visible in the critical Hausdorff measure. -/
theorem return_dimension (h : Returns.Returns M c l a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ (K : Set Ternary) (d : ℝ≥0),
      K ⊆ Cset M ∧ IsCompact K ∧ Root a b d ∧ dimH K = d ∧
      μH[(d:ℝ)] K = (rho^l)^(d:ℝ) := by
  obtain ⟨f,ok,eq⟩ := variable_code h ha hb
  obtain ⟨d,hd⟩ := root_exists ha hb
  have H := from_digits ha hb eq
  refine ⟨_,d,?_,H.compact,hd,H.dimension hd,H.measure hd⟩
  rintro _ ⟨x,rfl⟩
  exact ok x

theorem family_dimension (k : ℕ) :
    ∃ (K : Set Ternary) (d : ℝ≥0),
      K ⊆ Cset (621*81^k-20) ∧ IsCompact K ∧
      Root (4*k+3) (if k=0 then 12 else 12*k+6) d ∧ dimH K = d ∧
      μH[(d:ℝ)] K = (rho^(if k=0 then 10 else 12*k+8))^(d:ℝ) :=
  return_dimension (Returns.returns k) (by omega) (by split <;> omega)

theorem positive_of_code (c : BinaryCode M) : 0 < dimH (Cset M) := by
  obtain ⟨l,k,f,hk,ok,split⟩ := c
  have eq (x : Address) (n : ℕ) : len k k x n = k*n := by
    induction n with
    | zero => simp [len]
    | succ n ih => simp only [len,ih,ite_self,Nat.mul_succ]
  have code : Code (fun x => ⟨f x⟩) l k k := by
    apply from_digits hk hk
    intro t u n p ne
    rw [eq]
    exact split t u n p ne
  obtain ⟨d,hd⟩ := root_exists hk hk
  have sub : range (fun x => Ternary.mk (f x)) ⊆ Cset M := by
    rintro _ ⟨t,rfl⟩
    exact ok t
  exact (ENNReal.coe_pos.mpr hd.1).trans_le ((code.dimension hd).symm.le.trans (dimH_mono sub))

/-- The arithmetic cover test is equivalent to positive Hausdorff
dimension in the genuine base-three metric. -/
theorem positive_iff_content (hm : 0 < M) :
    0 < dimH (Cset M) ↔ PositiveContent M := by
  constructor
  · intro h
    apply (metric_location hm).2.2.mpr
    intro ct
    exact h.ne' (dimH_zero_of_countable ct)
  · intro h
    exact positive_of_code ((dichotomy hm).2.mpr (uncountable_of_content h))

theorem dimension_location (hm : 0 < M) :
    (Good M ↔ TwoReturns (Carry M) 0) ∧
    (0 < dimH (Cset M) ↔ Branches M) ∧
    (0 < dimH (Cset M) ↔ ¬ CountableInputs M) := by
  obtain ⟨a,b,c⟩ := metric_location hm
  exact ⟨a,(positive_iff_content hm).trans b,(positive_iff_content hm).trans c⟩

theorem dimension_coincidence {k : ℕ} (u : 3^k ≤ M) (v : 2*M < 3*3^k) :
    (Good M ↔ 0 < dimH (Cset M)) ∧ (0 < dimH (Cset M) ↔ Low M) := by
  obtain ⟨a,b⟩ := coincidence u v
  have e := positive_iff_content ((pow_pos (by decide : 0 < (3:ℕ)) k).trans_le u)
  exact ⟨a.trans e.symm,e.trans b⟩

theorem dimension_separation (k t : ℕ) :
    let m := 3^t*(621*81^k-20)
    ¬ Good m ∧ 0 < dimH (Cset m) := by
  obtain ⟨a,b,_⟩ := shifted_family k t
  exact ⟨a,positive_of_code b⟩

end Cantor.Walk
