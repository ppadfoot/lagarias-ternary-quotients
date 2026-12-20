import Order
import Weight

/-! Transfer the integer packing theorem to harmonic weights in a shell. -/
namespace Cantor
open Finset
open scoped Classical

theorem pack_good (m : ℕ) (hm : 100 ≤ m) :
    weight (3^(3*m^4)) (fun d => 3^(3*(m-1)^4) < d ∧ CantorDen d ∧
      ¬ many m d ∧ ¬ repeated (3^(5*m)) d ∧ ¬ overlap (3^(5*m)) d ∧
      ¬ slow (3^(5*m)) d) ≤ (1/2:ℝ)^m := by
  let L : ℕ := 3^(3*(m-1)^4)
  let P := fun d : ℕ => L < d ∧ CantorDen d ∧
      ¬ many m d ∧ ¬ repeated (3^(5*m)) d ∧ ¬ overlap (3^(5*m)) d ∧
      ¬ slow (3^(5*m)) d
  let S := (Icc 1 (3^(3*m^4))).filter P
  have B : S.card * 2^m ≤ L := by
    rw [← length_toList S]
    apply Packing.shell_packing hm S.toList S.nodup_toList
    intro d hd
    obtain ⟨hi,hl,h,ha,hb,hc,he⟩ := mem_filter.mp (mem_toList.mp hd)
    exact ⟨(mem_Icc.mp hi).2,h,fast_order hm hl ha hb hc he⟩
  have lpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 3))
  calc
    _ = ∑ d ∈ S, (d : ℝ)⁻¹ := by
      change weight _ P = _
      rw [weight, show S = (Icc 1 (3^(3*m^4))).filter P by rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    _ ≤ S.card • (1 / (L : ℝ)) := by
      apply sum_le_card_nsmul
      intro d hd
      rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one lpos
        (Nat.cast_le.mpr (mem_filter.mp hd).2.1.le)
    _ ≤ _ := by
      rw [nsmul_eq_mul, ← mul_div_assoc, mul_one, div_pow, one_pow,
        div_le_div_iff₀ lpos (by positivity), one_mul]
      exact_mod_cast B

end Cantor
