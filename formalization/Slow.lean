import Weight
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fourth exceptional set. Only finite products are used. -/
namespace Cantor
open Finset
open scoped Classical

private def testProduct (J : ℕ) := ∏ j ∈ Icc 1 J, (3^j - 1 : ℕ)

private theorem test_pos (J : ℕ) : 0 < testProduct J := by
  apply Finset.prod_pos
  intro j hj
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 3) (by have := (mem_Icc.mp hj).1; omega))

private def bank (i : ℕ) : Finset ℕ :=
  (testProduct (3^(2*(i+1)))).primeFactors.filter (fun p => 3^(5*i) < p ∧ 3 ≤ p)

private theorem bank_size (i : ℕ) : (bank i).card ≤ 3^(4*(i+1)) := by
  let J := 3^(2*(i+1))
  have hs : bank i ⊆ (testProduct J).primeFactors := filter_subset _ _
  have div : ∏ p ∈ bank i, p ∣ testProduct J :=
    dvd_trans (prod_dvd_prod_of_subset _ _ id hs) (Nat.prod_primeFactors_dvd _)
  have he : J*J = 3^(4*(i+1)) := by
    unfold J
    rw [← pow_add]; congr 1; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
  calc
    _ = ∏ _p ∈ bank i, (3:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ bank i, p := prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => (mem_filter.mp hp).2.2)
    _ ≤ testProduct J := Nat.le_of_dvd (test_pos _) div
    _ ≤ ∏ _j ∈ Icc 1 J, (3:ℕ)^J := by
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj =>
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 3) (mem_Icc.mp hj).2)
    _ = _ := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, he]

private theorem bank_hit {X n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hu : n ≤ X)
    (h : slow (3^(5*m)) n) : ∃ i ∈ Ico m (X+1), ∃ p ∈ bank i, p ∣ n := by
  obtain ⟨p,hp,hpn,hp0,j,hj,hs,hmod⟩ := h
  let i := Nat.log (3^5) (p-1)
  have ha : (3^5)^m ≤ p-1 := by rw [← pow_mul]; omega
  have hmi : m ≤ i := Nat.le_log_of_pow_le (by decide) ha
  have hp3 : 3 ≤ p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ 5*m by omega)
    omega
  have hi : 3^(5*i) < p := by
    rw [pow_mul]
    have := Nat.pow_log_le_self (3^5) (x:=p-1) (by omega)
    unfold i; omega
  have hiX : i ≤ X :=
    (Nat.log_le_self _ _).trans ((Nat.sub_le _ _).trans ((Nat.le_of_dvd hn hpn).trans hu))
  have hpu : p ≤ 3^(5*(i+1)) := by
    rw [pow_mul]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 3^5) (p-1)
    unfold i; omega
  have hjJ : j ≤ 3^(2*(i+1)) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    refine hs.trans ((Nat.pow_le_pow_left hpu 2).trans ?_)
    rw [← pow_mul, ← pow_mul, show 5*(i+1)*2 = 2*(i+1)*5 by omega]
  have dp : p ∣ 3^j - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq (hmod.trans (Nat.mod_eq_of_lt hp.one_lt).symm))
  refine ⟨i,mem_Ico.mpr ⟨hmi,by omega⟩,p,mem_filter.mpr ⟨?_,hi,hp3⟩,hpn⟩
  exact Nat.mem_primeFactors.mpr ⟨hp,dvd_trans dp (dvd_prod_of_mem (fun j => (3^j-1:ℕ))
    (mem_Icc.mpr ⟨hj,hjJ⟩)),(test_pos _).ne'⟩

private theorem bank_loss (X i : ℕ) :
    weight X (fun n => ∃ p ∈ bank i, p ∣ n) ≤ 81*(harmonic X:ℝ)*(1/3:ℝ)^i := by
  have hh := harmonic_pos_real X
  refine (weight_union X (bank i) (fun p n => p ∣ n)).trans ?_
  calc
    _ ≤ ∑ _p ∈ bank i, (harmonic X:ℝ) / 3^(5*i) := by
      apply sum_le_sum
      intro p hp
      have ⟨hl,hu⟩ := (mem_filter.mp hp).2
      refine (weight_dvd X p (by omega)).trans (div_le_div_of_nonneg_left hh (by positivity) ?_)
      exact_mod_cast hl.le
    _ = (bank i).card * ((harmonic X:ℝ) / 3^(5*i)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3:ℝ)^(4*(i+1)) * ((harmonic X:ℝ) / 3^(5*i)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bank_size i) (by positivity)
    _ = _ := by
      rw [show 4*(i+1) = 4*i+4 by omega, show 5*i = 4*i+i by omega, pow_add, pow_add, div_pow]
      field_simp
      ring

theorem loss_slow (X m : ℕ) (hm : 1 ≤ m) :
    weight X (slow (3^(5*m))) ≤ 162*(harmonic X : ℝ) / 3^m := by
  have hh := harmonic_pos_real X
  refine (weight_mono (X:=X) (fun _ hn hu => bank_hit hm hn hu)).trans ?_
  refine (weight_union X (Ico m (X+1)) (fun i n => ∃ p ∈ bank i, p ∣ n)).trans ?_
  refine (sum_le_sum (fun i _ => bank_loss X i)).trans ?_
  rw [← Finset.mul_sum]
  have h := geom_sum_Ico_le_of_lt_one (m:=m) (n:=X+1) (x:=(1/3:ℝ)) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 81*(harmonic X:ℝ) by positivity)).trans ?_
  rw [div_pow, one_pow]
  have g : (1:ℝ) - 1/3 = 2/3 := by norm_num
  rw [g, div_div_eq_mul_div]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hh (show 0 ≤ (3:ℝ)^m by positivity)]
end Cantor
