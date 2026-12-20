import Std

/-! A parity obstruction on the pairs of opposite nonzero residues.
The only multipliers we need are 2 and 3. For the latter, the action
is explicitly a shuffle of three intervals, reversing one of them. -/
namespace Cantor
namespace PairSign

/-- Sum over 1,...,n. -/
private def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f (n+1)

private theorem eq_total {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h _ (by omega) (by omega), ih (fun i a b => h i a (by omega))]

private theorem split_total (m n : Nat) (f : Nat → Nat) :
    total (m+n) f = total m f + total n (fun i => f (m+i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc, Nat.add_assoc]

private theorem reverse_total (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (n+1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1 = 1+n by omega, split_total, show 1+n = n+1 by omega, total.eq_2 f n]
    have he : total n (fun i => f (n+1+1-(1+i))) = total n f := by
      conv => rhs; rw [← ih]
      exact eq_total fun i _ _ => congrArg f (by omega)
    rw [he]
    simp [total, Nat.add_comm]
    exact congrArg f (by omega)

private theorem complement {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i + g i = 1) : total n f + total n g = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total]
    have := ih (fun i a b => h i a (by omega))
    have := h (n+1) (by omega) (by omega)
    omega

private theorem shuffle (n : Nat) (f : Nat → Nat) :
    total (3*n) f =
      total n (fun i => f (3*i)) + total n (fun i => f (3*i-2)) +
      total n (fun i => f (3*i-1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+1+1+1 by omega, total, total, total, ih]
    rw [total.eq_2 _ n, total.eq_2 _ n, total.eq_2 _ n]
    rw [show 3*(n+1)-1 = 3*n+1+1 by omega,
               show 3*(n+1)-2 = 3*n+1 by omega,
               show 3*(n+1) = 3*n+2+1 by omega]
    omega

/-- One if the least positive representative lies in the upper half. -/
private def bit (g x : Nat) := if g < 2*(x%g) then 1 else 0

private theorem opposite {g x y : Nat} (hg : g % 2 = 1) (hx : x % g ≠ 0)
    (h : (x+y)%g = 0) : bit g x + bit g y = 1 := by
  have hh := Nat.mod_lt x (show 0 < g by omega)
  have hh' := Nat.mod_lt y (show 0 < g by omega)
  rw [Nat.add_mod] at h
  have hsum : x%g + y%g = g := by
    by_cases hlt : x%g + y%g < g
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hlt),
          Nat.mod_eq_of_lt (by omega)] at h
      omega
  unfold bit
  split <;> split <;> omega

private theorem nz {a i : Nat} (k : Nat) (hi : 0 < i) (hi' : i ≤ 3*a) :
    (3^k*i) % (6*a+1) ≠ 0 := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    omega
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, ← Nat.mul_mod_mod]
    intro h
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero h
    have := Nat.mod_lt (3^k*i) (show 0 < 6*a+1 by omega)
    have hlt : b < 3 := Nat.lt_of_mul_lt_mul_left
      (show (6*a+1)*b < (6*a+1)*3 by omega)
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases this with e|e|e <;> rw [e] at hb <;> omega





/-- Multiplication by 3 shuffles x ↦ 3x, -(3x-2), 3x-1, reversing
the middle interval of size a. For a even this preserves parity. -/
private theorem preserve {a z : Nat} (ha : a % 2 = 0)
    (hz : ∀ i, 0 < i → i ≤ 3*a → z*i%(6*a+1) ≠ 0) :
    total (3*a) (fun i => bit (6*a+1) (3*z*i)) % 2 =
    total (3*a) (fun i => bit (6*a+1) (z*i)) % 2 := by
  let f := fun i => bit (6*a+1) (z*i)
  let t := fun i => bit (6*a+1) (3*z*i)
  have h1 : total a t = total a (fun i => f (3*i)) := by
    apply eq_total
    intro i _ _
    dsimp [t, f]
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have h2 : total a (fun i => f (3*i-2)) + total a (fun i => t (a+i)) = a := by
    rw [← reverse_total a (fun i => t (a+i))]
    apply complement
    intro i hi hu
    apply opposite (by omega) (hz (3*i-2) (by omega) (by omega))
    rw [Nat.mul_assoc 3 z, Nat.mul_left_comm 3 z, ← Nat.mul_add,
        show 3*i-2+3*(a+(a+1-i)) = 6*a+1 by omega, Nat.mul_mod_left]
  have h3 : total a (fun i => t (a+a+i)) = total a (fun i => f (3*i-1)) := by
    apply eq_total
    intro i hi _
    dsimp [t, f, bit]
    rw [Nat.mul_assoc 3 z, Nat.mul_left_comm 3 z,
        show 3*(a+a+i) = (6*a+1)+(3*i-1) by omega, Nat.mul_add,
        Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  have ht : total (3*a) t =
      total a t + total a (fun i => t (a+i)) + total a (fun i => t (a+a+i)) := by
    rw [show 3*a = a+a+a by omega, split_total (a+a), split_total a]
  change total (3*a) t % 2 = total (3*a) f % 2
  rw [ht, h1, h3, shuffle]
  omega

private theorem threes (a k : Nat) (ha : a % 2 = 0) :
    total (3*a) (fun i => bit (6*a+1) (3^k*i)) % 2 = 0 := by
  induction k with
  | zero =>
    have hz : total (3*a) (fun i => bit (6*a+1) (3^0*i)) = total (3*a) (fun _ => 0) := by
      apply eq_total
      intro i _ hi
      rw [Nat.pow_zero, Nat.one_mul, bit, Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
    have hc (n : Nat) : total n (fun _ => 0) = 0 := by
      induction n <;> simp_all [total]
    rw [hz, hc]
  | succ k ih =>
    rw [Nat.pow_succ', preserve ha (fun _ h h' => nz k h h'), ih]



private theorem twos (b : Nat) :
    total (b+b) (fun i => bit (4*b+1) (2*i)) = b := by
  rw [split_total]
  apply complement
  intro i hi hu
  rw [bit, bit, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      if_neg (by omega), if_pos (by omega)]

theorem obstruction (h k : Nat) :
    ¬ (2%(24*h+13) = 3^k%(24*h+13) ∨ (2+3^k)%(24*h+13)=0) := by
  let g := 24*h+13
  let r := 12*h+6
  have he : total r (fun i => bit g (3^k*i)) % 2 = 0 := by
    rw [show g = 6*(4*h+2)+1 by unfold g; omega, show r = 3*(4*h+2) by unfold r; omega]
    exact threes _ k (by omega)
  have ho : total r (fun i => bit g (2*i)) = 6*h+3 := by
    rw [show g = 4*(6*h+3)+1 by unfold g; omega,
        show r = (6*h+3)+(6*h+3) by unfold r; omega]
    exact twos _
  intro hor
  rcases hor with h₁ | h₂
  · have eq : total r (fun i => bit g (2*i)) = total r (fun i => bit g (3^k*i)) := by
      apply eq_total
      intro i _ _
      change 2%g = 3^k%g at h₁
      rw [bit, bit, ← Nat.mod_mul_mod, h₁, Nat.mod_mul_mod]
    omega
  · have hc : total r (fun i => bit g (2*i)) + total r (fun i => bit g (3^k*i)) = r := by
      apply complement
      intro i hi hi'
      apply opposite (by unfold g; omega)
      · unfold r at hi'
        unfold g
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · change (2+3^k)%g=0 at h₂
        rw [← Nat.add_mul, ← Nat.mod_mul_mod, h₂, Nat.zero_mul, Nat.zero_mod]
    unfold r at *
    omega

end PairSign

/-- If g is 13 modulo 24, 2 cannot be a signed power of 3 modulo g. -/
theorem residue_obstruction {g k : Nat} (hg : g % 24 = 13) :
    ¬ (2 % g = 3 ^ k % g ∨ (2 + 3 ^ k) % g = 0) := by
  rw [show g = 24*(g/24)+13 by omega]
  exact PairSign.obstruction _ _

end Cantor
