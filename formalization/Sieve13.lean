import SieveLift

open Finset Filter Topology
namespace Cantor.Sieve
noncomputable section
open Classical
variable {T q b p d n P : ℕ} {K : Finset ℕ}

theorem count_filter (R : ℕ → Prop) (n : ℕ) :
    count R n = #((Icc 1 n).filter R) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have step : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext a
      simp only [mem_Icc,mem_insert]
      omega
    rw [count_succ, ih, step, filter_insert, hit]
    by_cases h : R (n+1)
    · rw [if_pos h,if_pos h, card_insert_of_not_mem (by simp)]
    · rw [if_neg h,if_neg h,add_zero]

/-- Divide into complete P-blocks, rounding the final block upward. -/
theorem period_bound (h : Modulus T K P) (n : ℕ) :
    count (Avoid T K) n ≤ (n/P+1)*P.totient := by
  let U := (range P).filter (fun a => P.Coprime a)
  have size : #(range (n/P+1) ×ˢ U) = (n/P+1)*P.totient := by
    rw [card_product,card_range]
    rfl
  rw [count_filter,← size]
  apply card_le_card_of_injOn (fun a => (a/P,a%P))
  · intro a ha
    obtain ⟨le,ok⟩ := mem_filter.mp ha
    have cop := h.unit ok
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp le).2)),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h.1),?_⟩⟩
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact cop
  · intro a _ b _ eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    have u := Nat.mod_add_div a P
    rw [e,f,Nat.mod_add_div] at u
    exact u.symm

theorem period_scaled (h : Modulus T K P) (hn : P ≤ n) :
    count (Avoid T K) n * P ≤ (2*n)*P.totient := by
  have two : (n/P+1)*P ≤ 2*n := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self n P) hn
  calc
    _ ≤ ((n/P+1)*P.totient)*P := Nat.mul_le_mul_right P (period_bound h n)
    _ = ((n/P+1)*P)*P.totient := mul_right_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ two

theorem density_zero (hT : 3 ≤ T) (block : Blocks T K) :
    Tendsto (fun n : ℕ => (count (Avoid T K) n : ℝ) / n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => lt_of_lt_of_le ha (by positivity)
  intro ε hε
  have pos : 0 < (base T : ℝ) := by exact_mod_cast base_pos T
  obtain ⟨i,hi⟩ := exists_nat_gt ((2 / ε) * base T)
  obtain ⟨P,hP,le⟩ := large hT block i
  have ph : 0 < (P : ℝ) := by exact_mod_cast hP.1
  have pf : 0 < (P.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hP.1
  have step : 2 / ε < (P : ℝ) / P.totient := lt_of_lt_of_le ((lt_div_iff₀ pos).mpr hi) le
  have upper := (div_lt_div_iff₀ hε pf).mp step
  apply eventually_atTop.mpr
  refine ⟨P,fun n hn => ?_⟩
  have nn : 0 < (n : ℝ) := by exact_mod_cast (hP.1.trans_le hn)
  have aux : (count (Avoid T K) n : ℝ) * P ≤ 2*n*P.totient := by
    exact_mod_cast period_scaled hP hn
  apply (div_lt_iff₀ nn).mpr
  apply lt_of_mul_lt_mul_right _ ph.le
  calc
    _ ≤ 2*(n : ℝ)*P.totient := aux
    _ = 2*P.totient*(n : ℝ) := mul_right_comm _ _ _
    _ < (P : ℝ)*ε*n := mul_lt_mul_of_pos_right upper nn
    _ = _ := by ring

theorem total (hT : 3 ≤ T) (n : ℕ) :
    count (Missing T) n ≤ ∑ K ∈ types T, count (Avoid T K) n := by
  let classes := fun K => (Icc 1 n).filter (Avoid T K)
  rw [count_filter]
  calc
    _ ≤ #((types T).biUnion classes) := by
      apply card_le_card
      intro q hq
      obtain ⟨inside,bad⟩ := mem_filter.mp hq
      obtain ⟨K,hK,ok⟩ := classify hT bad
      exact mem_biUnion.mpr ⟨K,hK,mem_filter.mpr ⟨inside,ok⟩⟩
    _ ≤ ∑ K ∈ types T, #(classes K) := card_biUnion_le
    _ = _ := sum_congr rfl fun _ _ => (count_filter _ n).symm

theorem main (T : ℕ) (hT : 3 ≤ T) :
    Tendsto (fun n : ℕ => (count (Missing T) n : ℝ) / n) atTop (𝓝 0) := by
  let f := fun (K : Finset ℕ) (n : ℕ) => (count (Avoid T K) n : ℝ) / n
  have sum0 := tendsto_finset_sum (f:=f) (a:=fun _ => (0 : ℝ)) (x:=atTop) (types T)
    (fun K hK => density_zero hT (mem_filter.mp hK).2)
  rw [sum_const_zero] at sum0
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) sum0
  dsimp only [f]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast total hT n

end
end Cantor.Sieve

/-- Almost all integers have a divisor congruent to 13 modulo 24
whose nontrivial factors exceed a prescribed threshold. -/
theorem Cantor.sieve13 (T : ℕ) (hT : 3 ≤ T) :
    Tendsto (fun n : ℕ => (Cantor.count (fun q => ¬ ∃ g : ℕ, g%24 = 13 ∧ g ∣ q ∧
      ∀ a, a ∣ g → 1 < a → T < a) n : ℝ) / n) atTop (𝓝 0) :=
  Cantor.Sieve.main T hT
