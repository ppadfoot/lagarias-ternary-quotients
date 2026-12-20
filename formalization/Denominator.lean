import Std

/-! A bounded sequence of original single-exit steps yields a reduced
fraction whose orbit under multiplication by three avoids the middle
third. All statements use integer arithmetic. -/
namespace Cantor

def OuterThirds (d x : Nat) : Prop :=
  0 < x ∧ x < d ∧ (3*x < d ∨ 2*d < 3*x)

def CantorDen (d : Nat) : Prop :=
  1 < d ∧ d % 3 ≠ 0 ∧ ∃ x, 0 < x ∧ x < d ∧ Nat.gcd x d = 1 ∧
    ∀ j : Nat, OuterThirds d ((3^j * x) % d)

namespace Forced

private theorem repeats (q : Nat) (f : Nat → Nat) (bound : ∀ i, f i < q) :
    ∃ x, ∀ b, ∃ t, b ≤ t ∧ f t = x := by
  induction q generalizing f with
  | zero => have := bound 0; omega
  | succ q ih =>
    by_cases h : ∀ b, ∃ t, b ≤ t ∧ f t = q
    · exact ⟨q,h⟩
    obtain ⟨u, hu⟩ := Classical.not_forall.mp h
    have low (i : Nat) : f (u+i) < q := by
      have hh := bound (u+i)
      have ne : f (u+i) ≠ q := fun h => hu ⟨u+i,by omega,h⟩
      omega
    obtain ⟨x, hx⟩ := ih (fun i => f (u+i)) low
    refine ⟨x, fun b => ?_⟩
    obtain ⟨t, h, hh⟩ := hx b
    exact ⟨u+t,by omega,hh⟩

private theorem orbit {q x : Nat} {f : Nat → Nat}
    (bound : ∀ i, 0 < f i ∧ f i < q)
    (single : ∀ i, 3*f (i+1) = f i ∨ 3*f (i+1) = f i + 2*q)
    (freq : ∀ b, ∃ t, b ≤ t ∧ f t = x) (j : Nat) :
    OuterThirds q ((3^j*x)%q) := by
  have back (i : Nat) : 3*f (i+1)%q = f i := by
    rcases single i with h|h
    · rw [h, Nat.mod_eq_of_lt (bound i).2]
    · rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (bound i).2]
  have jump (k i : Nat) : (3^k * f (i+k)) % q = f i := by
    induction k generalizing i with
    | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt (bound i).2]
    | succ k ih =>
      rw [Nat.pow_succ', Nat.mul_assoc, show i+(k+1) = i+1+k by omega,
          ← Nat.mul_mod_mod, ih, back]
  obtain ⟨t,ht,eq⟩ := freq (j+1)
  let i := t-j-1
  have hx : f (i+1+j) = x := by rw [show i+1+j=t by unfold i; omega,eq]
  rw [← hx, jump]
  refine ⟨(bound _).1, (bound _).2, ?_⟩
  have := single i
  have := bound i
  omega

private theorem divide {c d x : Nat} (h : OuterThirds (c*d) (c*x)) :
    OuterThirds d x := by
  obtain ⟨hp,hl,h⟩ := h
  have hx : 0 < x := by
    apply Classical.byContradiction
    intro hn
    rw [show x=0 by omega, Nat.mul_zero] at hp
    omega
  refine ⟨hx, Nat.lt_of_mul_lt_mul_left hl, ?_⟩
  rw [Nat.mul_left_comm 3 c, Nat.mul_left_comm 2 c] at h
  exact h.imp Nat.lt_of_mul_lt_mul_left Nat.lt_of_mul_lt_mul_left

end Forced

/-- All f i/q lie strictly between zero and one and avoid multiples
of g in the numerator. The reduced denominator shares a divisor with g. -/
theorem forced_denominator {q g : Nat} (hq : q % 3 ≠ 0) (hg : g ∣ q)
    (f : Nat → Nat) (openFrac : ∀ i, 0 < f i ∧ f i < q ∧ f i % g ≠ 0)
    (single : ∀ i, 3 * f (i+1) = f i ∨ 3 * f (i+1) = f i + 2*q) :
    ∃ d, CantorDen d ∧ d ∣ q ∧ Nat.gcd d g ≠ 1 := by
  obtain ⟨x,hx⟩ := Forced.repeats q f (fun i => (openFrac i).2.1)
  have horb := Forced.orbit (f := f) (q := q)
    (fun i => ⟨(openFrac i).1,(openFrac i).2.1⟩) single hx
  obtain ⟨t,_,ht⟩ := hx 0
  have fx := openFrac t
  rw [ht] at fx
  let c := Nat.gcd x q
  have hc : 0 < c := Nat.gcd_pos_of_pos_left q fx.1
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left x q
  obtain ⟨d,hd⟩ := Nat.gcd_dvd_right x q
  change x = c*a at ha
  change q = c*d at hd
  have had : Nat.gcd a d = 1 := by
    have ee : Nat.gcd x q = c := rfl
    rw [ha,hd,Nat.gcd_mul_left] at ee
    exact Nat.mul_left_cancel hc (ee.trans (Nat.mul_one c).symm)
  have hdiv : d ∣ q := by rw [hd]; exact Nat.dvd_mul_left d c
  have hap : 0 < a := by
    have hh := fx.1
    rw [ha] at hh
    apply Classical.byContradiction
    intro hn
    rw [show a=0 by omega, Nat.mul_zero] at hh
    omega
  have hlt : a < d := Nat.lt_of_mul_lt_mul_left (show c*a < c*d by rw [← ha,← hd]; exact fx.2.1)
  refine ⟨d, ⟨by omega, ?_, a, hap, hlt, had, ?_⟩, hdiv, ?_⟩
  · intro hm
    exact hq (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hm) hdiv))
  · intro j
    have h := horb j
    rw [ha, hd, Nat.mul_left_comm (3^j) c, Nat.mul_mod_mul_left] at h
    exact Forced.divide h
  · intro cop
    rw [hd] at hg
    have ng := Nat.dvd_gcd hg (Nat.dvd_mul_left g c)
    rw [Nat.gcd_mul_left, cop, Nat.mul_one] at ng
    exact fx.2.2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ng ⟨a, ha⟩))

end Cantor
