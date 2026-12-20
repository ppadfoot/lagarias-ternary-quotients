import Residue

/-! A local obstruction for consecutive forks in the pruned carry graph.
Write q=M+1 and n=2c+1. A discarded endpoint is a multiple of g.
The proof only uses natural numbers and the two edges at a fork. -/

namespace Cantor

def OddStep (q n t a b : Nat) : Prop :=
  3*t + 2*(a+b) = n + 2*a*q + 2

def OneLost (q g n t : Nat) : Prop :=
  ∃ w, w%g = 0 ∧
    ((OddStep q n t 0 0 ∧ OddStep q n w 1 1) ∨
     (OddStep q n t 1 1 ∧ OddStep q n w 0 0))

namespace Pruned

variable {q g x y z n t : Nat}

private theorem times (u : Nat) (h : x%g=y%g) :
    (u*x)%g = (u*y)%g := by
  rw [← Nat.mul_mod_mod u x, h, Nat.mul_mod_mod]

private theorem plus (u : Nat) (h : x%g=y%g) :
    (x+u)%g = (y+u)%g := by
  rw [← Nat.mod_add_mod x g u, h, Nat.mod_add_mod]

private theorem cancel (h : (x+y)%g = (x+z)%g) (hg : 0 < g) :
    y%g = z%g := by
  have t := plus (g-x%g) h
  have v : g-x%g + x%g = g := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt x hg))
  rw [show x+y+(g-x%g) = (g-x%g)+x+y by omega,
      show x+z+(g-x%g) = (g-x%g)+x+z by omega] at t
  rw [← Nat.mod_add_mod (g-x%g+x) g y, ← Nat.mod_add_mod (g-x%g+x) g z,
      ← Nat.add_mod_mod (g-x%g) x, v, Nat.mod_self,
      Nat.zero_add, Nat.zero_add] at t
  exact t

private def Sign (g x y : Nat) : Prop := x%g=y%g ∨ (x+y)%g=0

private theorem Sign.times (u : Nat) (h : Sign g x y) : Sign g (u*x) (u*y) := by
  rcases h with h | h
  · exact Or.inl (Pruned.times u h)
  · right
    rw [← Nat.mul_add, ← Nat.mul_mod_mod, h, Nat.mul_zero, Nat.zero_mod]

private theorem Sign.compare (hg : 0 < g) (a : Sign g x y) (b : Sign g x z) :
    Sign g y z := by
  rcases a with a | a <;> rcases b with b | b
  · exact Or.inl (a.symm.trans b)
  · exact Or.inr ((plus z a.symm).trans b)
  · right
    rw [Nat.add_comm]
    exact (plus y b.symm).trans a
  · exact Or.inl (cancel (a.trans b.symm) hg)

private theorem Sign.halve (hg : g%2=1) (h : Sign g (2*x) (2*y)) :
    Sign g x y := by
  have v : (g/2+1)*2 = g+1 := by omega
  have reduce (u : Nat) : ((g+1)*u)%g = u%g := by
    rw [Nat.succ_mul, Nat.add_comm, Nat.add_mul_mod_self_left]
  have t := h.times (g/2+1)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, v] at t
  rcases t with t | t
  · exact Or.inl (by simpa only [reduce] using t)
  · exact Or.inr (by rwa [← Nat.mul_add, reduce] at t)

/-- Single exits are multiplication by the inverse of three modulo g. -/
theorem single (hq : g ∣ q) {a b : Nat} (h : a+b=1)
    (e : OddStep q n t a b) : (3*t)%g = n%g := by
  unfold OddStep at e
  have v : 3*t = n+2*a*q := by omega
  obtain ⟨j,rfl⟩ := hq
  rw [v, Nat.mul_left_comm (2*a) g, Nat.add_mul_mod_self_left]

private theorem fork (hq : g ∣ q) (e : OneLost q g n t) :
    Sign g n 2 ∧ Sign g (3*t) 4 := by
  obtain ⟨w, hw, h⟩ := e
  have v : (3*w)%g = 0 := by rw [← Nat.mul_mod_mod, hw, Nat.mul_zero, Nat.zero_mod]
  have skip (u : Nat) : (u + 2*q)%g = u%g := by
    obtain ⟨j,rfl⟩ := hq
    rw [Nat.mul_left_comm 2 g, Nat.add_mul_mod_self_left]
  unfold OddStep at h
  simp only [Nat.mul_one, Nat.mul_zero] at h
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · have nv : n%g = 2%g := by
      rw [← skip n, show n+2*q=3*w+2 by omega, ← Nat.mod_add_mod, v, Nat.zero_add]
    refine ⟨Or.inl nv, Or.inl ?_⟩
    rw [show 3*t = n+2 by omega, plus 2 nv]
  · have nv : (n+2)%g = 0 := by rw [show n+2 = 3*w by omega, v]
    refine ⟨Or.inr nv, Or.inr ?_⟩
    rw [show 3*t+4=n+2+2*q by omega, skip, nv]

theorem run (hq : g ∣ q) {k : Nat} (f : Nat → Nat)
    (mid : ∀ i, i < k → ∃ a b, a+b=1 ∧ OddStep q (f i) (f (i+1)) a b) :
    (3^k * f k)%g = f 0%g := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b,h,e⟩ := mid k (Nat.lt_succ_self _)
    rw [Nat.pow_succ, Nat.mul_assoc, times (3^k) (single hq h e)]
    exact ih fun i hi => mid i (by omega)

end Pruned

/-- Two consecutive original forks with one discarded endpoint each
force 2 to be a signed power of three modulo g. Here k counts the
single-exit transitions strictly between the two forks. -/
theorem branch_relation {q g n k : Nat} (hg : g%2 = 1) (hq : g ∣ q)
    (f : Nat → Nat) (first : OneLost q g n (f 0))
    (mid : ∀ i, i < k → ∃ a b, a+b=1 ∧ OddStep q (f i) (f (i+1)) a b)
    (last : ∃ t, OneLost q g (f k) t) :
    2%g = 3^(k+1)%g ∨ (2+3^(k+1))%g=0 := by
  obtain ⟨t, endpt⟩ := last
  have far := (Pruned.fork hq endpt).1.times (3^(k+1))
  have travel := Pruned.times 3 (Pruned.run hq f mid)
  rw [← Nat.mul_assoc, ← Nat.pow_succ'] at travel
  have near := (Pruned.fork hq first).2
  have near' : Pruned.Sign g (3^(k+1) * f k) 4 := by
    rcases near with h | h
    · exact Or.inl (travel.trans h)
    · exact Or.inr ((Pruned.plus 4 travel).trans h)
  rw [Nat.mul_comm (3^(k+1)) 2] at far
  exact Pruned.Sign.halve (x := 2) (y := 3^(k+1)) hg
    (near'.compare (by omega) far)



/-- The arithmetic obstruction rules out any two consecutive lost exits. -/
theorem no_consecutive_lost {q g n k : Nat} (hg : g%24 = 13) (hq : g ∣ q)
    (f : Nat → Nat) (first : OneLost q g n (f 0))
    (mid : ∀ i, i < k → ∃ a b, a+b=1 ∧ OddStep q (f i) (f (i+1)) a b)
    (last : ∃ t, OneLost q g (f k) t) : False :=
  residue_obstruction (k := k+1) hg (branch_relation (by omega) hq f first mid last)

theorem odd_of_carry {M c d a b : Nat} (h : c+M*a=b+3*d) :
    OddStep (M+1) (2*c+1) (2*d+1) a b := by
  unfold OddStep
  rw [Nat.mul_add _ M 1, Nat.mul_one, Nat.mul_assoc 2 a M, Nat.mul_comm a M]
  omega

namespace Pruned

variable {M q g n t u : Nat}

/-- The two original exits cannot both be lost. -/
theorem fork_kept (hg : 4 < g) (hq : g ∣ q)
    (e : OddStep q n t 0 0) (f : OddStep q n u 1 1) :
    t%g ≠ 0 ∨ u%g ≠ 0 := by
  by_cases hu : u%g = 0
  · left
    intro ht
    have d := (fork hq (n := n) (t := t) ⟨u,hu,Or.inl ⟨e,f⟩⟩).2
    have hz : (3*t)%g = 0 := by rw [← Nat.mul_mod_mod, ht, Nat.mul_zero, Nat.zero_mod]
    rcases d with d | d
    · rw [hz, Nat.mod_eq_of_lt hg] at d
      omega
    · rw [← Nat.mod_add_mod, hz, Nat.zero_add, Nat.mod_eq_of_lt hg] at d
      omega
  · exact Or.inr hu

theorem single_kept (hq : g ∣ q) {a b : Nat} (ab : a+b=1)
    (hn : n%g ≠ 0) (e : OddStep q n t a b) : t%g ≠ 0 := by
  intro ht
  apply hn
  rw [← single hq ab e, ← Nat.mul_mod_mod, ht, Nat.mul_zero, Nat.zero_mod]

/-- At every retained carry there is a retained exit. The carry range
is also invariant, so this gives an infinite walk in a finite graph. -/
theorem retained_exit {c : Nat} (hm : M%3 = 1) (hg : 4 < g) (hq : g ∣ M+1)
    (hc : 2*c < M) (hn : (2*c+1)%g ≠ 0) :
    ∃ a b d : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c+M*a = b+3*d ∧
      2*d < M ∧ (2*d+1)%g ≠ 0 ∧ OddStep (M+1) (2*c+1) (2*d+1) a b := by
  rcases (show c%3=0 ∨ c%3=1 ∨ c%3=2 by omega) with h | h | h
  · have l : c+M*0 = 0+3*(c/3) := by omega
    have r : c+M*1 = 1+3*((c+M)/3) := by omega
    obtain e|e := fork_kept hg hq (odd_of_carry l) (odd_of_carry r)
    · exact ⟨0,0,c/3, by omega, by omega, l, by omega, e, odd_of_carry l⟩
    · exact ⟨1,1,(c+M)/3, by omega, by omega, r, by omega, e, odd_of_carry r⟩
  · have e : c+M*0 = 1+3*(c/3) := by omega
    exact ⟨0,1,c/3, by omega, by omega, e, by omega,
      single_kept hq rfl hn (odd_of_carry e), odd_of_carry e⟩
  · have e : c+M*1 = 0+3*((c+M)/3) := by omega
    exact ⟨1,0,(c+M)/3, by omega, by omega, e, by omega,
      single_kept hq rfl hn (odd_of_carry e), odd_of_carry e⟩

end Pruned
end Cantor
