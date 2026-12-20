import LossAux
import Weight

/-!
Three elementary sieve losses. The same covering estimate handles
repeated factors and pairs of primes sharing a large order divisor.
-/
namespace Cantor
open Finset

/-- An arithmetic cover, with overlaps allowed. -/
theorem divisor_cover {ι : Type} {X : ℕ} {P : ℕ → Prop}
    (s : Finset ι) (d : ι → ℕ) (pos : ∀ i ∈ s, 0 < d i)
    (cov : ∀ n, 1 ≤ n → n ≤ X → P n → ∃ i ∈ s, d i ∣ n) :
    weight X P ≤ (harmonic X : ℝ) * ∑ i ∈ s, (d i : ℝ)⁻¹ := by
  refine (weight_mono cov).trans ?_
  refine (weight_union X s (fun i n => d i ∣ n)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact weight_dvd X _ (pos i hi)

/-- Bound the harmonic weight of integers having many distinct prime factors
by counting all pairs (n, d) with d dividing n in the two possible orders. -/
theorem loss_many (X m : ℕ) : weight X (many m) ≤ (harmonic X : ℝ)^2 / 2^m := by
  classical
  rw [le_div_iff₀ (by positivity), mul_comm, weight, mul_sum]
  calc
    _ ≤ ∑ n ∈ Icc 1 X, ∑ d ∈ Icc 1 X, if d ∣ n then (n : ℝ)⁻¹ else 0 := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      by_cases h : many m n
      · rw [if_pos h, ← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : n.divisors ⊆ (Icc 1 X).filter (· ∣ n) := by
          intro d hd
          exact mem_filter.mpr ⟨mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hu⟩,
            Nat.dvd_of_mem_divisors hd⟩
        exact_mod_cast (many_divisors hl h).trans (card_le_card hsub)
      · rw [if_neg h, mul_zero]
        exact sum_nonneg fun d _ => by split <;> positivity
    _ = ∑ d ∈ Icc 1 X, weight X (fun n => d ∣ n) := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [weight]
      exact sum_congr rfl fun n _ => by by_cases h : d ∣ n <;> simp [h]
    _ ≤ ∑ d ∈ Icc 1 X, (harmonic X : ℝ) / d := by
      exact sum_le_sum fun d hd => weight_dvd X d (mem_Icc.mp hd).1
    _ = (harmonic X : ℝ)^2 := by
      simp only [div_eq_mul_inv, ← mul_sum, ← harmonic_real X, sq]

private theorem large_squares (X Y : ℕ) (hY : 0 < Y) :
    weight X (fun n => ∃ p : ℕ, Y < p ∧ p^2 ∣ n) ≤ (harmonic X : ℝ) / Y := by
  refine (divisor_cover (Ioc Y X) (fun p => p^2) ?_ ?_).trans ?_
  · intro p hp
    exact pow_pos (hY.trans (mem_Ioc.mp hp).1) _
  · rintro n hn hX ⟨p,hp,hd⟩
    exact ⟨p, mem_Ioc.mpr ⟨hp,(Nat.le_pow (by decide : 0 < 2)).trans
      ((Nat.le_of_dvd hn hd).trans hX)⟩,hd⟩
  · rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (harmonic_pos_real X)
    simpa only [Nat.cast_pow] using inverse_square_bound X Y hY

/-- For each small base p, use the least power reaching Y². -/
private theorem small_powers (X Y : ℕ) (hY : 0 < Y) :
    weight X (fun n => ∃ p : ℕ, 1 < p ∧ p ≤ Y ∧ ∃ a : ℕ, Y^2 ≤ p^a ∧ p^a ∣ n)
      ≤ (harmonic X : ℝ) / Y := by
  classical
  let e (p : ℕ) : ℕ := if hp : ∃ a : ℕ, Y^2 ≤ p^a then Nat.find hp else 0
  have large (p : ℕ) (hp : 1 < p) : ∃ a : ℕ, Y^2 ≤ p^a :=
    ⟨Y^2,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)⟩
  have lower (p : ℕ) (hp : 1 < p) : Y^2 ≤ p^(e p) := by
    rw [show e p = Nat.find (large p hp) from dif_pos (large p hp)]
    exact Nat.find_spec (large p hp)
  refine (divisor_cover (Ioc 1 Y) (fun p => p^(e p)) ?_ ?_).trans ?_
  · intro p hp
    exact (pow_pos hY 2).trans_le (lower p (mem_Ioc.mp hp).1)
  · rintro n _ _ ⟨p,hp,hy,a,h,hd⟩
    refine ⟨p, mem_Ioc.mpr ⟨hp,hy⟩, dvd_trans (pow_dvd_pow p ?_) hd⟩
    rw [show e p = Nat.find (large p hp) from dif_pos (large p hp)]
    exact Nat.find_min' (large p hp) h
  · rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (harmonic_pos_real X)
    calc
      _ ≤ ∑ _p ∈ Ioc 1 Y, ((Y : ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro p hp
        exact inv_anti₀ (by positivity) (by exact_mod_cast lower p (mem_Ioc.mp hp).1)
      _ ≤ (Y : ℝ) * ((Y : ℝ)^2)⁻¹ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Y 1) (by positivity)
      _ = (Y : ℝ)⁻¹ := by field_simp; ring

theorem loss_repeated (X Y : ℕ) (hY : 0 < Y) :
    weight X (repeated Y) ≤ 2*(harmonic X : ℝ)/Y := by
  unfold repeated
  refine (weight_or X _ _).trans ((add_le_add (large_squares X Y hY)
    (small_powers X Y hY)).trans ?_)
  exact le_of_eq (by ring)


private theorem write_residue {b p X : ℕ} (hp : 1 < p) (hX : p ≤ X)
    (hd : b ∣ p-1) : ∃ j ∈ Icc 1 X, b*j+1 = p := by
  have he := Nat.mul_div_cancel' hd
  refine ⟨(p-1)/b, mem_Icc.mpr ⟨?_,(Nat.div_le_self _ _).trans (by omega)⟩,by omega⟩
  by_contra! h
  rw [Nat.lt_one_iff.mp h, mul_zero] at he
  omega

private theorem residue_sum (X b : ℕ) (hb : 0 < b) :
    (∑ j ∈ Icc 1 X, ((↑(b*j+1) : ℝ))⁻¹) ≤ (b : ℝ)⁻¹ * (harmonic X : ℝ) := by
  rw [harmonic_real,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← mul_inv]
  have hj' : 0 < j := (mem_Icc.mp hj).1
  apply inv_anti₀ (by positivity)
  push_cast
  linarith

private theorem residue_pair_sum (X b : ℕ) (hb : 0 < b) :
    (∑ t ∈ Icc 1 X ×ˢ Icc 1 X, ((↑((b*t.1+1)*(b*t.2+1)) : ℝ))⁻¹)
     ≤ ((b : ℝ)^2)⁻¹ * (harmonic X : ℝ)^2 := by
  rw [sum_product]
  simp only [Nat.cast_mul, mul_inv, ← mul_sum, ← sum_mul, ← sq, ← inv_pow]
  simpa only [mul_pow, inv_pow] using
    pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (residue_sum X b hb) 2

/-- Distinct primes p and q sharing b | p−1 and b | q−1 are covered by
one product (bj+1)(bk+1). The residue sums separate into a square. -/
theorem loss_overlap (X Y : ℕ) (hY : 0 < Y) :
    weight X (overlap Y) ≤ (harmonic X : ℝ)^3/Y := by
  refine (divisor_cover (Ioc Y X ×ˢ (Icc 1 X ×ˢ Icc 1 X))
    (fun t => (t.1 * t.2.1 + 1)*(t.1 * t.2.2 + 1)) ?_ ?_).trans ?_
  · intro t _
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · rintro n hn hX ⟨p,q,hp,hq,hpn,hqn,hne,hy⟩
    let b := Nat.gcd (p-1) (q-1)
    have hpx := (Nat.le_of_dvd hn hpn).trans hX
    have hqx := (Nat.le_of_dvd hn hqn).trans hX
    have hb : b ≤ X := (Nat.gcd_le_left _ (Nat.sub_pos_of_lt hp.one_lt)).trans
      ((Nat.sub_le _ _).trans hpx)
    obtain ⟨j,hj,h1⟩ := write_residue hp.one_lt hpx (Nat.gcd_dvd_left (p-1) (q-1))
    obtain ⟨k,hk,h2⟩ := write_residue hq.one_lt hqx (Nat.gcd_dvd_right (p-1) (q-1))
    refine ⟨(b,j,k), mem_product.mpr ⟨mem_Ioc.mpr ⟨hy,hb⟩,
      mem_product.mpr ⟨hj,hk⟩⟩,?_⟩
    change (b*j+1)*(b*k+1) ∣ n
    change b*j+1 = p at h1
    change b*k+1 = q at h2
    rw [h1,h2]
    exact ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpn hqn
  · rw [sum_product]
    calc
      _ ≤ (harmonic X : ℝ) * ∑ b ∈ Ioc Y X, ((b : ℝ)^2)⁻¹ * (harmonic X : ℝ)^2 := by
        apply mul_le_mul_of_nonneg_left _ (harmonic_pos_real X)
        exact sum_le_sum fun b hb => residue_pair_sum X b (hY.trans (mem_Ioc.mp hb).1)
      _ ≤ (harmonic X : ℝ) * ((Y : ℝ)⁻¹ * (harmonic X : ℝ)^2) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (inverse_square_bound X Y hY) (sq_nonneg _))
          (harmonic_pos_real X)
      _ = (harmonic X : ℝ)^3 / Y := by ring

end Cantor
