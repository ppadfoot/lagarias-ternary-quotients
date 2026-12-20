import Periodic
import Returns

/-!
The coordinate-free return criterion connected with the actual ternary
carry relation. The edge label is the input digit. The output digit
and next carry, when they exist, are forced by division by three.
-/
namespace Cantor.Walk

def Carry (M c a d : Nat) : Prop :=
  a ≤ 1 ∧ ∃ b, b ≤ 1 ∧ M*a+c = b+3*d

theorem carry_deterministic (M : Nat) : Deterministic (Carry M) := by
  rintro c a d e ⟨_,b,hb,h⟩ ⟨_,b',hb',h'⟩
  omega

variable {M c d k x : Nat}

theorem Path.prepend {V A : Type} {E : V → A → V → Prop} {u v w : V} {a : A}
    (h : E u a v) (p : Path E v w) : Path E u w := by
  induction p with
  | refl => exact .step (.refl _) h
  | step _ e ih => exact .step ih e

private theorem to_word {a : Nat} (e : Carry M c a d) :
    Returns.Path M c d 1 a := by
  obtain ⟨ha,b,hb,h⟩ := e
  exact ⟨word_singleton ha,b,word_singleton hb,h⟩

theorem path_to_word (p : Path (Carry M) c d) :
    ∃ k x, Returns.Path M c d k x := by
  induction p with
  | refl =>
    exact ⟨0,0,rfl,0,rfl,by simp⟩
  | step _ e ih =>
    obtain ⟨k,x,h⟩ := ih
    exact ⟨_,_,h.concat (to_word e)⟩

private theorem split_word (h : Returns.Path M c d (k+1) x) :
    ∃ w, Carry M c (x%3) w ∧ Returns.Path M w d k (x/3) := by
  obtain ⟨hx,y,hy,eq⟩ := h
  rw [Word] at hx hy
  rw [Nat.pow_succ', Nat.mul_assoc] at eq
  have t := congrArg (M * ·) (Nat.div_add_mod x 3)
  dsimp only at t
  rw [Nat.mul_add, Nat.mul_left_comm M 3] at t
  refine ⟨(M*(x%3)+c)/3, ⟨hx.2, y%3, hy.2, ?_⟩, hx.1, y/3, hy.1, ?_⟩ <;> omega

theorem word_to_path (h : Returns.Path M c d k x) : Path (Carry M) c d := by
  induction k generalizing c x with
  | zero =>
    obtain ⟨hx,y,hy,eq⟩ := h
    simp [Word] at hx hy
    simp [hx,hy] at eq
    rw [eq]
    exact .refl _
  | succ k ih =>
    obtain ⟨w,e,h'⟩ := split_word h
    exact Path.prepend e (ih h')

theorem word_to_return (hk : 0 < k) (h : Returns.Path M c c k x) :
    Return (Carry M) c (x%3) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨w,e,r⟩ := split_word h
    exact ⟨w,e,word_to_path r⟩

private theorem word_padding {n : Nat} (h : Word k x) (le : k ≤ n) : Word n x := by
  have t := word_append h (word_zero (n-k))
  rw [Nat.add_sub_of_le le, Nat.mul_zero, Nat.add_zero] at t
  exact t

private theorem witness_loop (h : Good M) : Return (Carry M) 0 1 := by
  obtain ⟨_,n,hn,hd,hp⟩ := h
  obtain ⟨s,a,e⟩ := dig_low hn hd
  rw [e, Nat.mul_left_comm M (3^s), dig_shift] at hp
  rw [e, dig_shift] at hd
  obtain ⟨k,hk⟩ := hd
  obtain ⟨l,hl⟩ := hp
  have h : Returns.Path M 0 0 (k+l+1) (3*a+1) :=
    ⟨word_padding hk (by omega), M*(3*a+1), word_padding hl (by omega), by simp⟩
  have t := word_to_return (by omega) h
  rwa [show (3*a+1)%3 = 1 by omega] at t

private theorem loop_witness (hm : 0 < M) {a : Nat} (ha : a ≠ 0)
    (r : Return (Carry M) 0 a) : Good M := by
  obtain ⟨w,e,p⟩ := r
  obtain ⟨k,x,h⟩ := path_to_word p
  obtain ⟨hx,y,hy,eq⟩ := (to_word e).concat h
  simp only [Nat.mul_zero, Nat.add_zero] at eq
  exact ⟨hm, _, by omega, ⟨_,hx⟩, ⟨_,eq.symm ▸ hy⟩⟩

/-- Location matters. At zero, two distinct returns mean a finite witness. -/
theorem good_iff_two_returns (hm : 0 < M) :
    Good M ↔ TwoReturns (Carry M) 0 := by
  constructor
  · intro h
    exact ⟨0,1,by decide,⟨0,⟨by decide,0,by decide,by simp⟩,.refl _⟩,witness_loop h⟩
  · rintro ⟨a,b,ne,ha,hb⟩
    by_cases h : a = 0
    · exact loop_witness hm (by omega : b ≠ 0) hb
    · exact loop_witness hm h ha

theorem carry_bound (hm : 0 < M) (p : Path (Carry M) 0 d) : 2*d < M := by
  induction p with
  | refl => omega
  | @step u w a _ e ih =>
    obtain ⟨ha,b,_,h⟩ := e
    have t := Nat.mul_le_mul_left M ha
    rw [Nat.mul_one] at t
    omega

/-- This periodicity conclusion is specific to the ternary multiplication graph. -/
theorem carry_periodic (hm : 0 < M) {v u : Nat → Nat} (start : v 0 = 0)
    (valid : ∀ i, Carry M (v i) (u i) (v (i+1)))
    (noTwo : ∀ c, Path (Carry M) 0 c → ¬TwoReturns (Carry M) c) :
    ∃ s p : Nat, 0 < p ∧ PeriodicFrom v s p ∧ PeriodicFrom u s p := by
  apply periodic_of_no_two_returns (E:=Carry M) (v:=v) (u:=u) (carry_deterministic M) valid (List.range M)
  · intro i
    have p := segment valid (Nat.zero_le i)
    rw [start] at p
    have := carry_bound hm p
    exact List.mem_range.mpr (by omega)
  · rwa [start]

/-- Every sporadic multiplier of the proposed family has a reachable positive
    carry admitting returns with different first digits. -/
theorem family_two_returns (k : Nat) :
    Path (Carry (621*81^k-20)) 0 (69*81^k) ∧
    TwoReturns (Carry (621*81^k-20)) (69*81^k) := by
  obtain ⟨⟨x,p⟩,⟨y,hy,r⟩,⟨z,hz,s⟩⟩ := Returns.returns k
  refine ⟨word_to_path p,y%3,z%3,by omega,word_to_return (by omega) r,?_⟩
  exact word_to_return (by split <;> omega) s

end Cantor.Walk
