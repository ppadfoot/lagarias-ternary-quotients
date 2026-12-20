import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Shell
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset
namespace Cantor
open scoped Classical

theorem harmonic_real (X : ℕ) : (harmonic X : ℝ) = ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ := by
  have e : harmonic X = ∑ i ∈ Icc 1 X, (i : ℚ)⁻¹ := by
    rw [harmonic, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => (i : ℚ)⁻¹) 0 X (c := 1)]
    simp only [Nat.add_one, Nat.Ico_succ_right]
  simp only [e, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem harmonic_pos_real (X : ℕ) : 0 ≤ (harmonic X : ℝ) := by
  rw [harmonic_real]
  exact sum_nonneg fun _ _ => by positivity

theorem weight_mono {X : ℕ} {P Q : ℕ → Prop} (h : ∀ n, 1 ≤ n → n ≤ X → P n → Q n) :
    weight X P ≤ weight X Q := by
  unfold weight
  apply sum_le_sum
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  split_ifs with hp hq hq
  · exact le_rfl
  · exact (hq (h n hl hu hp)).elim
  · positivity
  · exact le_rfl

theorem weight_or (X : ℕ) (P Q : ℕ → Prop) :
    weight X (fun n => P n ∨ Q n) ≤ weight X P + weight X Q := by
  unfold weight
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have hn : 0 ≤ (n:ℝ)⁻¹ := by positivity
  by_cases a : P n <;> by_cases b : Q n <;> simp [a,b,hn]

theorem weight_union {ι : Type} (X : ℕ) (s : Finset ι) (P : ι → ℕ → Prop) :
    weight X (fun n => ∃ i ∈ s, P i n) ≤ ∑ i ∈ s, weight X (P i) := by
  unfold weight
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro n _
  have h (i : ι) (_hi : i ∈ s) : 0 ≤ (if P i n then (n:ℝ)⁻¹ else 0) := by
    split <;> positivity
  split
  · next he =>
    obtain ⟨i,hi,hp⟩ := he
    simpa only [if_pos hp] using single_le_sum h hi
  · exact sum_nonneg h

theorem weight_dvd (X d : ℕ) (hd : 0 < d) :
    weight X (fun n => d ∣ n) ≤ (harmonic X : ℝ) / d := by
  rw [harmonic_real, Finset.sum_div]
  let S := (Icc 1 X).filter (fun n => d ∣ n)
  have he : weight X (fun n => d ∣ n) = ∑ i ∈ S, (i:ℝ)⁻¹ := by
    simp only [S,weight,sum_filter]
    apply sum_congr rfl
    intro n _
    split_ifs <;> rfl
  rw [he]
  have sub : S.image (· / d) ⊆ Icc 1 X := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdiv) hd, (Nat.div_le_self n d).trans hu⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f:=fun i : ℕ => (i:ℝ)⁻¹ / d)
    (fun i _ _ => div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg i)) (Nat.cast_nonneg d)))
  rw [sum_image]
  · apply sum_le_sum
    intro i hi
    have e : (d:ℝ) * ((i/d:ℕ):ℝ) = i := by
      exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hi).2
    rw [div_eq_mul_inv, ← mul_inv_rev, e]
  · intro i hi j hj eq
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (d * ·) eq).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
end Cantor
