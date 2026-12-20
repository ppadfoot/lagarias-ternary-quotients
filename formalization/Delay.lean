import Digits

/-!
For Q = 27 · 81^k and M = 23Q - 20 we rule out M·A = Q·B for
nonzero ternary digit integers. At each cut, move *four* digits from the
unread tails into the prefixes. This forces the next input block to be
0011 (value 4), since 20 · 4 = 81 - 1. No carry table is required.
-/
namespace Cantor.Delay

private theorem digCut {a : Nat} (ha : Dig a) (j : Nat) : Dig (a / 3^j) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact dig_div ih

private theorem digUnit {a : Nat} (ha : Dig a) : a%3 ≤ 1 := by
  obtain ⟨k,h⟩ := ha
  cases k with
  | zero => simp [Word] at h; simp [h]
  | succ k => rw [Word] at h; exact h.2

private theorem tail {a : Nat} (ha : Dig a) (j : Nat) : 2*(a % 3^j) < 3^j := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Nat.pow_succ']
    have := digUnit (digCut ha j)
    rw [← Nat.mod_mul_right_div_self, Nat.mul_comm (3^j) 3] at this
    have hm := Nat.div_add_mod (a%(3*3^j)) (3^j)
    rw [Nat.mod_mul_left_mod] at hm
    have hp := Nat.mul_le_mul_left (3^j) this
    omega

private theorem block {a : Nat} (ha : Dig a) :
    a%81 ≤ 40 ∧
    (a%81 ≤ 3 ∨ a%81 = 4 ∨ a%81 ≥ 9) ∧
    (a%81 ≤ 13 ∨ a%81 ≥ 27) ∧
    (a%81 ≤ 7 ∨ a%81 = 9 ∨ a%81 = 10 ∨ a%81 = 12 ∨ a%81 = 13 ∨ a%81 ≥ 27) := by
  have h₀ := digUnit ha
  have h₁ := digUnit (dig_div ha)
  have h₂ := digUnit (dig_div (dig_div ha))
  have h₃ := digUnit (dig_div (dig_div (dig_div ha)))
  omega

private theorem gapStart {w : Nat} (hw : Dig w) :
    (w ≤ 40 ∨ w ≥ 81) ∧
    (w ≤ 88 ∨ w = 90 ∨ w = 91 ∨ w = 93 ∨ w = 94 ∨ w ≥ 108) := by
  have := block hw
  omega

def Window (Q M v w : Nat) : Prop :=
  2*(M*v) ≤ 2*(Q*w) + Q ∧ 2*(Q*w) ≤ 2*(M*v) + M

private theorem cut {Q M A B : Nat} (hq : 0 < Q) (hm : 0 < M) (ha : Dig A) (hb : Dig B)
    (he : M*A = Q*B) (j : Nat) : Window Q M (A/3^j) (B/3^j) := by
  have a := Nat.mul_lt_mul_of_pos_left (tail ha j) hm
  have b := Nat.mul_lt_mul_of_pos_left (tail hb j) hq
  rw [Nat.mul_left_comm M 2] at a
  rw [Nat.mul_left_comm Q 2] at b
  have eq := he
  rw [← Nat.div_add_mod A (3^j), ← Nat.div_add_mod B (3^j),
      Nat.mul_add, Nat.mul_add, Nat.mul_left_comm M (3^j), Nat.mul_left_comm Q (3^j)] at eq
  rw [Nat.mul_comm M (3^j)] at a
  rw [Nat.mul_comm Q (3^j)] at b
  constructor <;> apply Nat.le_of_lt <;> apply Nat.lt_of_mul_lt_mul_left (a := 3^j) <;>
    rw [Nat.mul_add, Nat.mul_left_comm (3^j) 2, Nat.mul_left_comm (3^j) 2] <;> omega


private def Phase (Q h : Nat) : Prop :=
  h = 0 ∨ (81 ≤ h ∧ ∃ j : Nat, Q = 27 * (81^j*h))

private theorem phaseBound {Q h : Nat} (hQ : 27 ≤ Q) (hh : Phase Q h) :
    27*h ≤ Q ∧ (h = 0 ∨ 2187 ≤ Q) := by
  rcases hh with rfl | ⟨hl,j,hj⟩
  · omega
  · have hp : 1 ≤ 81^j := Nat.pow_pos (by decide)
    have := Nat.mul_le_mul_right h hp
    omega

private theorem nextPhase {Q h : Nat} (hh : Phase Q h) :
    Phase Q (81*h) ∨ 81*h = 3*Q := by
  rcases hh with rfl | ⟨hl,j,hj⟩
  · exact Or.inl (Or.inl rfl)
  · cases j with
    | zero => simp at hj; omega
    | succ j =>
      left
      exact Or.inr ⟨by omega,j,by rw [Nat.pow_succ, Nat.mul_assoc (81^j)] at hj; exact hj⟩

private def Live (Q M v w : Nat) : Prop :=
  ∃ p h : Nat, (p = Q ∨ p = 2*Q ∨ p = 4*Q ∨ p = 5*Q) ∧ Phase Q h ∧
    Q*w+1 = M*v + p + h

private theorem start {Q M v w : Nat}
    (scale : ∃ k : Nat, Q = 27 * 81^k) (hm : M + 20 = 23*Q)
    (hv : v = 3 ∨ v = 4) (hw : Dig w) (win : Window Q M v w) : v = 4 ∧ Live Q M v w := by
  obtain ⟨k,hk⟩ := scale
  have hp : 1 ≤ 81^k := Nat.pow_pos (by decide)
  have hQ : 27 ≤ Q := by omega
  have gap := gapStart hw
  unfold Window at win
  rcases hv with rfl | rfl
  · rcases gap.1 with h | h
    · have := Nat.mul_le_mul_left Q h; omega
    · have := Nat.mul_le_mul_left Q h; omega
  · refine ⟨rfl, ?_⟩
    cases k with
    | zero =>
      simp at hk
      subst Q
      exact ⟨27*w+1 - M*4,0,by omega, Or.inl rfl,by omega⟩
    | succ k =>
      have hQ' : 2187 ≤ Q := by omega
      have hw₁ : 92 ≤ w := by
        apply Classical.byContradiction
        intro h
        have := Nat.mul_le_mul_left Q (by omega : w ≤ 91)
        omega
      have hw₂ : w ≤ 103 := by
        apply Classical.byContradiction
        intro h
        have := Nat.mul_le_mul_left Q (by omega : 104 ≤ w)
        omega
      have phase : Phase Q 81 := Or.inr ⟨Nat.le_refl _,k,hk⟩
      rcases (by omega : w = 93 ∨ w = 94) with rfl | rfl
      · exact ⟨Q,81,by omega,phase,by omega⟩
      · exact ⟨2*Q,81,by omega,phase,by omega⟩


/-- The window forces a unique input block. The endpoints 3, 4, 9,
13, 27 are the endpoints of three elementary Cantor gaps. -/
private theorem forceFour {Q M p h x y a b : Nat} (hQ : 27 ≤ Q) (hm : M + 20 = 23*Q)
    (hp : p = Q ∨ p = 2*Q ∨ p = 4*Q ∨ p = 5*Q) (hh : Phase Q h)
    (eq : b + 81 = a + 81*p + 81*h)
    (win : 2*(a + M*x) ≤ 2*(b + Q*y) + Q ∧ 2*(b + Q*y) ≤ 2*(a + M*x) + M)
    (hx : (x ≤ 3 ∨ x = 4 ∨ x ≥ 9) ∧ (x ≤ 13 ∨ x ≥ 27)) (hy : y ≤ 40) :
    p = Q ∧ x = 4 := by
  have hb := phaseBound hQ hh
  have hmax := Nat.mul_le_mul_left Q hy
  rcases hp with hp | hp | hp
  · rcases hx.1 with h | h | h
    · have := Nat.mul_le_mul_left M h; omega
    · exact ⟨hp,h⟩
    · have := Nat.mul_le_mul_left M h; omega
  · rcases (by omega : x ≤ 4 ∨ x ≥ 9) with h | h
    · have := Nat.mul_le_mul_left M h; omega
    · have := Nat.mul_le_mul_left M h; omega
  · rcases hx.2 with h | h
    · have := Nat.mul_le_mul_left M h; omega
    · have := Nat.mul_le_mul_left M h; omega

private theorem step {Q M v w x y : Nat} (hQ : 27 ≤ Q) (hm : M + 20 = 23*Q)
    (prev : Live Q M v w)
    (win : Window Q M (81*v+x) (81*w+y))
    (hx : (x ≤ 3 ∨ x = 4 ∨ x ≥ 9) ∧ (x ≤ 13 ∨ x ≥ 27))
    (hy : y ≤ 40 ∧ (y ≤ 7 ∨ y = 9 ∨ y = 10 ∨ y = 12 ∨ y = 13 ∨ y ≥ 27)) :
    x = 4 ∧ (∃ h : Nat, 27*h ≤ Q ∧ Q*w+1 = M*v+Q+h) ∧
      Live Q M (81*v+x) (81*w+y) := by
  obtain ⟨p,h,hp,hh,eq⟩ := prev
  unfold Window at win
  rw [Nat.mul_add M, Nat.mul_add Q, Nat.mul_left_comm M 81, Nat.mul_left_comm Q 81] at win
  obtain ⟨peq,xeq⟩ := forceFour hQ hm hp hh (a := 81*(M*v)) (b := 81*(Q*w)) (by omega)
      win hx hy.1
  subst p x
  refine ⟨rfl,⟨h,(phaseBound hQ hh).1,eq⟩,?_⟩
  unfold Live
  rw [Nat.mul_add M, Nat.mul_add Q, Nat.mul_left_comm M 81, Nat.mul_left_comm Q 81]
  have low : 8 ≤ y := by
    apply Classical.byContradiction
    intro he
    have := Nat.mul_le_mul_left Q (by omega : y ≤ 7)
    have := phaseBound hQ hh
    omega
  have high : y ≤ 22 := by
    apply Classical.byContradiction
    intro he
    have := Nat.mul_le_mul_left Q (by omega : y ≥ 23)
    omega
  cases nextPhase hh with
  | inl new =>
    have := phaseBound hQ new
    have hy' : 11 ≤ y := by
      apply Classical.byContradiction
      intro he
      have := Nat.mul_le_mul_left Q (by omega : y ≤ 10)
      omega
    rcases (by omega : y=12 ∨ y=13) with rfl | rfl
    · exact ⟨Q,81*h,by omega,new,by omega⟩
    · exact ⟨2*Q,81*h,by omega,new,by omega⟩
  | inr wrap =>
    rcases (by omega : y=9 ∨ y=10 ∨ y=12 ∨ y=13) with rfl | rfl | rfl | rfl
    · exact ⟨Q,0,by omega,Or.inl rfl,by omega⟩
    · exact ⟨2*Q,0,by omega,Or.inl rfl,by omega⟩
    · exact ⟨4*Q,0,by omega,Or.inl rfl,by omega⟩
    · exact ⟨5*Q,0,by omega,Or.inl rfl,by omega⟩


private theorem scaleDig {a : Nat} (ha : Dig a) (n : Nat) : Dig (81^n*a) := by
  rw [show 81^n = 3^(4*n) by rw [Nat.pow_mul]]
  exact (dig_shift _ _).mpr ha

private theorem scaleDiv (a n j : Nat) :
    81^(n+1)*a / 3^j / 81 = 81^n*a / 3^j := by
  rw [Nat.pow_succ', Nat.mul_assoc, Nat.div_div_eq_div_mul, Nat.mul_comm (3^j) 81,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 81)]


/-- Synchronized, most-significant-first prefixes at block depth n.
The leading power of the input is 3. Every additional block is four
ternary digits. The window is non-strict to allow infinite tails. -/
structure Trace (Q M : Nat) (v w : Nat → Nat) : Prop where
  lead : v 0 = 3 ∨ v 0 = 4
  da : ∀ n, Dig (v n)
  db : ∀ n, Dig (w n)
  delA : ∀ n, v (n+1) / 81 = v n
  delB : ∀ n, w (n+1) / 81 = w n
  win : ∀ n, Window Q M (v n) (w n)

private theorem next {Q M : Nat} {v w : Nat → Nat} (hQ : 27 ≤ Q)
    (hm : M + 20 = 23*Q) (t : Trace Q M v w) (n : Nat) (prev : Live Q M (v n) (w n)) :
    v (n+1) = 81*v n+4 ∧ (∃ h : Nat, 27*h ≤ Q ∧ Q*w n+1 = M*v n+Q+h) ∧
      Live Q M (v (n+1)) (w (n+1)) := by
  have hx := block (t.da (n+1))
  have hy := block (t.db (n+1))
  have win := t.win (n+1)
  have ex := Nat.div_add_mod (v (n+1)) 81
  have ey := Nat.div_add_mod (w (n+1)) 81
  rw [t.delA] at ex
  rw [t.delB] at ey
  rw [← ex, ← ey] at win ⊢
  obtain ⟨h,hh,hl⟩ := step hQ hm prev win ⟨hx.2.1,hx.2.2.1⟩ ⟨hy.1,hy.2.2.2⟩
  exact ⟨by omega,hh,hl⟩

private theorem scaleBound {Q : Nat} (scale : ∃ k : Nat, Q = 27 * 81^k) : 27 ≤ Q := by
  obtain ⟨k,hk⟩ := scale
  have : 1 ≤ 81^k := Nat.pow_pos (by decide)
  omega

private theorem traceLive {Q M : Nat} {v w : Nat → Nat} (scale : ∃ k : Nat, Q = 27 * 81^k)
    (hm : M + 20 = 23*Q) (t : Trace Q M v w) (n : Nat) :
    Live Q M (v n) (w n) ∧ 20*v n+1 = 81^(n+1) := by
  induction n with
  | zero =>
    obtain ⟨h,hl⟩ := start scale hm t.lead (t.db 0) (t.win 0)
    exact ⟨hl, by rw [h]⟩
  | succ n ih =>
    obtain ⟨hx,_,hl⟩ := next (scaleBound scale) hm t n ih.1
    exact ⟨hl, by rw [Nat.pow_succ 81 (n+1)]; omega⟩

/-- All input prefixes read 11 followed by n repetitions of 0011. -/
theorem rigidity {Q M : Nat} {v w : Nat → Nat} (scale : ∃ k : Nat, Q = 27 * 81^k)
    (hm : M + 20 = 23*Q) (t : Trace Q M v w) (n : Nat) :
    20*v n+1 = 81^(n+1) :=
  (traceLive scale hm t n).2

theorem unique {Q M : Nat} {v w a b : Nat → Nat} (scale : ∃ k : Nat, Q = 27 * 81^k)
    (hm : M + 20 = 23*Q) (t : Trace Q M v w) (u : Trace Q M a b) :
    v = a ∧ w = b := by
  have hQ := scaleBound scale
  have same : v = a := by
    funext n
    have := rigidity scale hm t n
    have := rigidity scale hm u n
    omega
  subst a
  refine ⟨rfl,?_⟩
  funext n
  obtain ⟨h,hh,eq⟩ := (next hQ hm t n (traceLive scale hm t n).1).2.1
  obtain ⟨l,hl,e⟩ := (next hQ hm u n (traceLive scale hm u n).1).2.1
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro he
    have := Nat.mul_le_mul_left Q (by omega : b n + 1 ≤ w n)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · apply Classical.byContradiction
    intro he
    have := Nat.mul_le_mul_left Q (by omega : w n + 1 ≤ b n)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

private theorem forced {Q M A B j : Nat} (scale : ∃ k : Nat, Q = 27 * 81^k)
    (hQ : 27 ≤ Q) (hm : M + 20 = 23*Q) (ha : Dig A) (hb : Dig B)
    (he : M*A = Q*B) (lead : A/3^j = 3 ∨ A/3^j = 4) (n : Nat) :
    Live Q M (81^n*A / 3^j) (81^n*B / 3^j) := by
  have t : Trace Q M (fun i => 81^i*A / 3^j) (fun i => 81^i*B / 3^j) := by
    refine ⟨by simpa using lead, fun i => digCut (scaleDig ha i) j,
      fun i => digCut (scaleDig hb i) j, fun i => scaleDiv A i j, fun i => scaleDiv B i j, ?_⟩
    intro i
    have he' : M*(81^i*A) = Q*(81^i*B) := by
      rw [Nat.mul_left_comm M, Nat.mul_left_comm Q, he]
    exact cut (by omega) (by omega) (scaleDig ha i) (scaleDig hb i) he' j
  exact (traceLive scale hm t n).1

/-- No positive finite ternary digit numbers can have ratio (23Q-20)/Q. -/
theorem excluded {Q M A B : Nat} (scale : ∃ k : Nat, Q = 27 * 81^k)
    (hm : M + 20 = 23*Q) (ha : Dig A) (hb : Dig B) (large : 3 ≤ A)
    (he : M*A = Q*B) : False := by
  have hQ : 27 ≤ Q := by
    obtain ⟨k,hk⟩ := scale
    have : 1 ≤ 81^k := Nat.pow_pos (by decide)
    omega
  obtain ⟨t,lo,hi⟩ := dig_scale (by omega : 0 < A) ha
  cases t with
  | zero => simp at hi; omega
  | succ j =>
    have pos : 0 < 3^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ'] at lo
    rw [Nat.pow_succ', Nat.pow_succ'] at hi
    have l := (Nat.le_div_iff_mul_le pos).mpr lo
    have u := (Nat.div_lt_iff_lt_mul pos).mpr (show A < 5*3^j by omega)
    have live := forced scale hQ hm ha hb he (by omega : A/3^j=3 ∨ A/3^j=4) j
    obtain ⟨p,h,hp,_,eq⟩ := live
    have done (a : Nat) : 81^j*a / 3^j = 27^j*a := by
      rw [show 81 = 3*27 from rfl, Nat.mul_pow, Nat.mul_assoc, Nat.mul_div_cancel_left _ pos]
    rw [done A,done B,Nat.mul_left_comm Q, Nat.mul_left_comm M,he] at eq
    omega

/-- All indices, including k = 0 (M = 601), by one proof. -/
theorem sporadic (k : Nat) : ¬ Good (621*3^(4*k)-20) := by
  let Q := 27*81^k
  let M := 621*3^(4*k)-20
  have hp : 1 ≤ 81^k := Nat.pow_pos (by decide)
  have hm : M+20 = 23*Q := by
    unfold M Q
    rw [show 3^(4*k) = 81^k by rw [Nat.pow_mul]]
    omega
  rintro ⟨_,n,hn,hd,hb⟩
  have ha : Dig (Q*n) := by
    unfold Q
    rw [Nat.mul_assoc]
    exact (dig_shift 3 _).mpr (scaleDig hd k)
  have hlo : 3 ≤ Q*n := by
    have hu := Nat.mul_le_mul_left Q (show 1 ≤ n from hn)
    unfold Q at *
    omega
  exact excluded ⟨k,rfl⟩ hm ha hb hlo (Nat.mul_left_comm M Q n)



/-- The input 11.(0011)... and the output with one modified block. -/
def input : Nat → Nat
  | 0 => 4
  | n+1 => 81*input n + 4

def output (k : Nat) : Nat → Nat
  | 0 => if k=0 then 90 else 93
  | n+1 => 81*output k n + (if n+1=k then 9 else 12)

private def residual (k n : Nat) : Nat := if n < k then 81^(n+1) else 0

private theorem prefix_eq {Q M k : Nat} (hs : Q = 27*81^k) (hm : M+20 = 23*Q) (n : Nat) :
    Q*output k n + 1 = M*input n + Q + residual k n := by
  induction n with
  | zero =>
    cases k with
    | zero => simp [input,output,residual] at *; omega
    | succ k => simp [input,output,residual]; omega
  | succ n ih =>
    rw [input,output,Nat.mul_add Q,Nat.mul_add M,Nat.mul_left_comm Q 81,
        Nat.mul_left_comm M 81]
    if he : n+1 = k then
      rw [if_pos he, residual, if_neg (by omega)]
      rw [residual, if_pos (by omega)] at ih
      rw [← he] at hs
      omega
    else
      rw [if_neg he]
      if h : n < k then
        rw [residual, if_pos (by omega), Nat.pow_succ 81 (n+1)]
        rw [residual, if_pos h] at ih
        omega
      else
        rw [residual, if_neg (by omega)]
        rw [residual, if_neg h] at ih
        omega

/-- Existence in the same symbolic formulation as uniqueness. -/
theorem canonical {Q M k : Nat} (hs : Q = 27*81^k) (hm : M+20 = 23*Q) :
    Trace Q M input (output k) := by
  have hQ := scaleBound ⟨k,hs⟩
  refine ⟨Or.inr rfl,?_,?_,?_,?_,?_⟩
  · intro n
    induction n with
    | zero => exact ⟨2,by simp [input,Word]⟩
    | succ n ih =>
      rw [input,Nat.add_comm]
      exact dig_append (show Word 4 4 by simp [Word]) ih
  · intro n
    induction n with
    | zero =>
      rw [output]; split
      · exact ⟨5, by simp [Word]⟩
      · exact ⟨5, by simp [Word]⟩
    | succ n ih =>
      rw [output, Nat.add_comm]
      split
      · exact dig_append (show Word 4 9 by simp [Word]) ih
      · exact dig_append (show Word 4 12 by simp [Word]) ih
  · intro n; rw [input]; omega
  · intro n; rw [output]; split <;> omega
  · intro n
    have := prefix_eq hs hm n
    have bound : 27 * residual k n ≤ Q := by
      rw [residual]
      split
      · next h =>
          have := Nat.pow_le_pow_right (by decide : 0 < 81) (show n+1 ≤ k from h)
          omega
      · omega
    unfold Window
    omega

end Cantor.Delay
