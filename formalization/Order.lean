import Shell
import Packing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
For any positive period j modulo n, put b(p) = gcd(j,p-1) for every
prime divisor p of n. Fermat's theorem gives the same congruence with
exponent b(p) modulo p whenever p > 3. Multiplication of the resulting
local inequalities only loses the pairwise gcds of the shifted primes.
-/
namespace Cantor
open Finset

private theorem gcd_prod_bound (a Y : ℕ) (s : Finset ℕ) (ha : 0 < a)
    (h : ∀ p ∈ s, Nat.gcd a (p-1) ≤ Y) :
    Nat.gcd a (∏ p ∈ s, (p-1)) ≤ Y^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, card_insert_of_not_mem hp, Nat.pow_succ']
    have A := h p (mem_insert_self _ _)
    have B := ih (fun q hq => h q (mem_insert_of_mem hq))
    have D := Nat.gcd_mul_dvd_mul_gcd a (p-1) (∏ q ∈ s, (q-1))
    exact le_trans (Nat.le_of_dvd
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ ha)) D)
      (Nat.mul_le_mul A B)

/-- A partial least common multiple is a divisor of both j and the
product of the shifted primes. Adding a factor costs at most one
power of Y for each earlier factor. -/
private theorem common_multiple (j Y : ℕ) (s : Finset ℕ) (hY : 0 < Y)
    (hp : ∀ p ∈ s, 1 < p)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.gcd (p-1) (q-1) ≤ Y) :
    ∃ w : ℕ, w ∣ j ∧ w ∣ ∏ p ∈ s, (p-1) ∧
      (∏ p ∈ s, Nat.gcd j (p-1)) ≤ Y^(s.card^2)*w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_dvd _,one_dvd _,by simp⟩
  | @insert p s he ih =>
    have inc : ∀ q ∈ s, q ∈ insert p s := fun _ hq => mem_insert_of_mem hq
    have mem : p ∈ insert p s := mem_insert_self _ _
    obtain ⟨w, dw, pw, lower⟩ := ih (fun q hq => hp q (inc q hq))
      (fun r hr q hq => h r (inc r hr) q (inc q hq))
    let b := Nat.gcd j (p-1)
    have db : b ∣ p-1 := Nat.gcd_dvd_right _ _
    have loss : Nat.gcd b w ≤ Y^s.card := by
      have dg := (Nat.gcd_dvd_gcd_of_dvd_left w db).trans
        (Nat.gcd_dvd_gcd_of_dvd_right (p-1) pw)
      have pp : 0 < p-1 := by have := hp p mem; omega
      refine le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pp) dg) ?_
      apply gcd_prod_bound _ _ _ pp
      intro q hq
      exact h p mem q (inc q hq) (fun eq => he (eq ▸ hq))
    refine ⟨Nat.lcm b w,Nat.lcm_dvd (Nat.gcd_dvd_left _ _) dw,?_,?_⟩
    · rw [prod_insert he]
      exact (Nat.lcm_dvd_mul b w).trans (mul_dvd_mul db pw)
    · rw [prod_insert he, card_insert_of_not_mem he]
      calc
        _ ≤ b * (Y^(s.card^2)*w) := Nat.mul_le_mul_left b lower
        _ = Y^(s.card^2)*(Nat.gcd b w * Nat.lcm b w) := by
          rw [Nat.gcd_mul_lcm, Nat.mul_left_comm b]
        _ ≤ Y^(s.card^2)*(Y^s.card * Nat.lcm b w) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ loss)
        _ ≤ _ := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
          apply Nat.mul_le_mul_right
          apply Nat.pow_le_pow_right hY
          rw [show (s.card+1)^2 = s.card^2+2*s.card+1 by ring]
          omega

private theorem reduced_period {n p j : ℕ} (h : 3^j % n = 1) (hn : 1 < n)
    (hp : p.Prime) (pd : p ∣ n) (large : 3 < p) :
    3^(Nat.gcd j (p-1)) % p = 1 := by
  have cop : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr
    (fun d => Nat.not_le_of_lt large (Nat.le_of_dvd (by decide : 0 < 3) d))).symm
  have hp₁ : 3^(p-1) ≡ 1 [MOD p] := by
    rw [← Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient cop
  have hp₂ : 3^j ≡ 1 [MOD p] := Nat.ModEq.of_dvd pd
    (show 3^j ≡ 1 [MOD n] from h.trans (Nat.mod_eq_of_lt hn).symm)
  have D (k : ℕ) : 1 ≡ 3^k [MOD p] ↔ p ∣ 3^k-1 :=
    Nat.modEq_iff_dvd' (Nat.pow_pos (by decide : 0 < 3))
  have g := Nat.dvd_gcd ((D j).mp hp₂.symm) ((D _).mp hp₁.symm)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at g
  exact Eq.trans (show 3^(Nat.gcd j (p-1)) % p = 1 % p from ((D _).mpr g).symm)
    (Nat.mod_eq_of_lt hp.one_lt)

private theorem factor_bound {n p j Y : ℕ} (hj : 0 < j) (h : 3^j % n = 1)
    (hn : 1 < n) (hp : p.Prime) (pd : p ∣ n) (hY : 3 ≤ Y)
    (hb : ¬ repeated Y n) (hd : ¬ slow Y n) :
    (p^(n.factorization p))^2 ≤ Y^4 * (Nat.gcd j (p-1))^5 := by
  have dv : p^(n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have u := Nat.gcd_pos_of_pos_left (p-1) hj
  by_cases large : Y < p
  · have e : n.factorization p ≤ 1 := by
      by_contra hp₂
      exact hb (.inl ⟨p,large,(pow_dvd_pow p (by omega : 2 ≤ n.factorization p)).trans dv⟩)
    have R : p^2 < Nat.gcd j (p-1) ^ 5 := by
      by_contra! hsmall
      exact hd ⟨p,hp,pd,large,_,u,hsmall,reduced_period h hn hp pd (by omega)⟩
    have ep : p^(n.factorization p) ≤ p := by simpa using Nat.pow_le_pow_right hp.pos e
    exact (Nat.pow_le_pow_left ep 2).trans
      (R.le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
  · have e : p^(n.factorization p) < Y^2 := by
      by_contra! e
      exact hb (.inr ⟨p,hp.one_lt,by omega,_,e,dv⟩)
    have sq := Nat.pow_le_pow_left e.le 2
    rw [← Nat.pow_mul Y 2 2] at sq
    exact sq.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos u))

/-- The arithmetic inequality before choosing the scales. -/
theorem period_bound {m n j Y : ℕ} (hj : 0 < j) (h : 3^j % n = 1)
    (hn : 1 < n) (hY : 3 ≤ Y) (ha : ¬ many m n) (hb : ¬ repeated Y n)
    (hc : ¬ overlap Y n) (hd : ¬ slow Y n) :
    n^2 ≤ Y^(4*m+5*m^2) * j^5 := by
  have hp (p : ℕ) (e : p ∈ n.primeFactors) := Nat.mem_primeFactors.mp e
  have pro : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n :=
    Nat.factorization_prod_pow_eq_self (by omega)
  have bd : n^2 ≤ (Y^4)^n.primeFactors.card *
      (∏ p ∈ n.primeFactors, Nat.gcd j (p-1))^5 := by
    calc
      n^2 = ∏ p ∈ n.primeFactors, (p^(n.factorization p))^2 := by
        rw [prod_pow, pro]
      _ ≤ ∏ p ∈ n.primeFactors, (Y^4 * (Nat.gcd j (p-1))^5) := by
        apply prod_le_prod (by intros; omega)
        intro p e
        exact factor_bound hj h hn (hp p e).1 (hp p e).2.1 hY hb hd
      _ = _ := by rw [prod_mul_distrib, prod_const, prod_pow]
  have pos : 0 < Y := by omega
  obtain ⟨w,dw,_,lower⟩ := common_multiple j Y n.primeFactors pos
    (fun p e => (hp p e).1.one_lt)
    (fun p e q f ne => Nat.le_of_not_gt fun bad =>
      hc ⟨p,q,(hp p e).1,(hp q f).1,(hp p e).2.1,(hp q f).2.1,ne,bad⟩)
  have small : n.primeFactors.card ≤ m := Nat.le_of_not_gt ha
  have est : (∏ p ∈ n.primeFactors, Nat.gcd j (p-1)) ≤ Y^(m^2) * j :=
    lower.trans (Nat.mul_le_mul (Nat.pow_le_pow_right pos (Nat.pow_le_pow_left small 2))
      (Nat.le_of_dvd hj dw))
  apply bd.trans
  calc
    _ ≤ (Y^4)^m * (Y^(m^2)*j)^5 := Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.pow_pos pos) small) (Nat.pow_le_pow_left est _)
    _ = _ := by
      rw [mul_pow,← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add,
        Nat.mul_comm (m^2)]

private theorem exponent_budget {m : ℕ} (hm : 100 ≤ m) :
    5*m*(4*m+5*m^2) + (m-1)^4*5 ≤ (3*(m-1)^4)*2 := by
  let a := m-1
  have ha : 99 ≤ a := by unfold a; omega
  have a2 : 99*a ≤ a^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ ha
  have a3 : 99*a^2 ≤ a^3 := by rw [Nat.pow_succ' (n := 2)]; exact Nat.mul_le_mul_right _ ha
  have a4 : 99*a^3 ≤ a^4 := by rw [Nat.pow_succ' (n := 3)]; exact Nat.mul_le_mul_right _ ha
  have loss : 5*m*(4*m+5*m^2) = 25*a^3 + 95*a^2 + 115*a + 45 := by
    rw [show m = a+1 by unfold a; omega]
    ring
  change _ + a^4*5 ≤ (3*a^4)*2
  omega

/-- All four exceptional sets removed, the lower packing cutoff follows
for any modulus in the shell, without a coprimality assumption. -/
theorem fast_order {m n : ℕ} (hm : 100 ≤ m) (hl : 3^(3*(m-1)^4) < n)
    (ha : ¬ many m n) (hb : ¬ repeated (3^(5*m)) n)
    (hc : ¬ overlap (3^(5*m)) n) (hd : ¬ slow (3^(5*m)) n) :
    Packing.LongOrder n (3^((m-1)^4)) := by
  intro j hj low period
  have hY : 3 ≤ 3^(5*m) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 5*m)
  have hn : 1 < n := Nat.lt_of_le_of_lt (Nat.pow_pos (by decide)) hl
  have ub := period_bound hj period hn hY ha hb hc hd
  apply (Nat.not_le_of_lt (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)))
  refine ub.trans ?_
  calc
    _ ≤ (3^(5*m))^(4*m+5*m^2) * (3^((m-1)^4))^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low.le 5)
    _ ≤ (3^(3*(m-1)^4))^2 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (exponent_budget hm)

end Cantor
