import Std

/-! Local two-cell expansion, using only linear arithmetic after
    distributing products.  h = 3^(k-1), m is the multiplier. -/
namespace Cantor

structure BandData (h m : Nat) : Prop where
  pos : 0 < h
  left : 3*h < m
  right : 2*m < 9*h
  unit : m % 3 = 1

structure Safe (h m d c : Nat) : Prop where
  nonzero : 0 < d
  lower : 2*(m*d) ≤ 6*(h*c) + 3*h
  upper : 6*(h*c) ≤ 2*(m*d) + m
  cut : 2*c ≤ 3*d

variable {h m c d x u v : Nat}

theorem BandData.start (B : BandData h m) : Safe h m h (m/3) := by
  obtain ⟨hp, hl, hr, hm⟩ := B
  have e : m = 3 * (m / 3) + 1 := by omega
  have p := congrArg (fun y : Nat => h*y) e
  dsimp only at p
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm h 3] at p
  rw [Nat.mul_comm h m] at p
  constructor <;> omega

theorem Safe.one (B : BandData h m) (H : Safe h m 1 c) : c = 1 := by
  obtain ⟨_, hl, _, _⟩ := B
  obtain ⟨_, l, _, cut⟩ := H
  rw [Nat.mul_one] at l
  by_cases ce : c = 0
  · rw [ce, Nat.mul_zero] at l
    omega
  · omega

theorem Safe.neighbors (B : BandData h m)
    (U : Safe h m (3*x) u) (V : Safe h m (3*x+1) v) :
    u < v ∧ v ≤ u+2 := by
  obtain ⟨hp, hl, hr, hm⟩ := B
  obtain ⟨_, ul, uu, _⟩ := U
  obtain ⟨_, vl, vu, _⟩ := V
  simp only [Nat.mul_add, Nat.mul_one] at vl vu
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := h)
    omega
  · apply Nat.le_of_not_gt
    intro contra
    have w := Nat.mul_le_mul_left h (show u+3 ≤ v by omega)
    rw [Nat.mul_add] at w
    omega

/-- Admissibility of input a, including the cut on the next state. -/
def Allows (d c a : Nat) : Prop :=
  (a = 0 ∧ c%3 ≠ 2 ∧ (d%3 = 0 ∨ 2*c < 3*d ∨ c%3 = 1)) ∨
  (a = 1 ∧ c%3 ≠ 1)

theorem allows_one (d c : Nat) : Allows d c 0 ∨ Allows d c 1 := by
  unfold Allows
  omega

theorem allows_pair (B : BandData h m)
    (U : Safe h m (3*x) u) (V : Safe h m (3*x+1) v) :
    (Allows (3*x) u 0 ∧ Allows (3*x+1) v 1) ∨
    (Allows (3*x) u 1 ∧ Allows (3*x+1) v 0) := by
  have := U.neighbors B V
  have hu := U.cut
  have hv := V.cut
  unfold Allows
  omega

theorem advance (B : BandData h m) (H : Safe h m d c)
    (hd : d%3 ≤ 1) (dx : d/3 = x) (hx : x > 0) {a : Nat}
    (A : Allows d c a) :
    ∃ b c' : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c + m*a = b + 3*c' ∧
      Safe h m (x + h*a) c' := by
  obtain ⟨hp, hl, hr, hm⟩ := B
  obtain ⟨_, l, r, cut⟩ := H
  obtain ⟨b, c', ab, bb, eq, ct⟩ :
      ∃ b c' : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c + m*a = b + 3*c' ∧
        2*c' ≤ 3*(x+h*a) := by
    refine ⟨(c+m*a)%3, (c+m*a)/3, ?_⟩
    rcases A with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
  refine ⟨b,c',ab,bb,eq,?_,?_ ,?_,ct⟩
  · omega
  · have t := congrArg (fun y : Nat => h*y) eq
    dsimp only at t
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm h m, Nat.mul_left_comm h 3] at t
    have e : d = 3*x + d%3 := by omega
    rw [e, Nat.mul_add, Nat.mul_left_comm m 3] at l
    have i := Nat.mul_le_mul_left h bb
    rw [Nat.mul_one] at i
    rw [Nat.mul_add]
    omega
  · have t := congrArg (fun y : Nat => h*y) eq
    dsimp only at t
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm h m, Nat.mul_left_comm h 3] at t
    have e : d = 3*x + d%3 := by omega
    rw [e, Nat.mul_add, Nat.mul_left_comm m 3] at r
    have i := Nat.mul_le_mul_left m hd
    rw [Nat.mul_one] at i
    rw [Nat.mul_add]
    omega

end Cantor
