import Std
/-!
Integer quotients of ternary Cantor numbers
Timofei Iuzhakov  |  Version 5.0.0, 20 December 2026
Standalone version of the eight modules for Sections 1–3, Lean 4.19.0.
Run  lean Lagarias110.lean  with the standard library only.

Read Cantor.Good in Part 2 and the public theorems in Part 8 first.
The local inequality is Safe.cut in Part 3. Growth.grows in Part 4
uses balance_strict from Part 1. Part 5 has a hypothesis FirstBand,
discharged in Part 8 by the theorem band of Part 4.

This is an alternative to importing Main in the accompanying Lake project.
The two distributions define the same constants. Do not import both.
Developed with the assistance of OpenAI ChatGPT and Codex.
-/

/-! ## Part 1 · Balance -/

namespace Cantor

/-- A ternary word of length k on the alphabet {0,1}, padded on the left. -/
def Word : Nat → Nat → Prop
  | 0, d => d = 0
  | k+1, d => Word k (d/3) ∧ d%3 ≤ 1

theorem word_zero (k : Nat) : Word k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨ih, by decide⟩

theorem word_pow {j k : Nat} (h : j < k) : Word k (3^j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact ⟨word_zero k, by decide⟩
    | succ j =>
      have hw := ih (j:=j) (by omega)
      rw [Word, Nat.pow_succ]
      constructor
      · rwa [show 3^j * 3 / 3 = 3^j by omega]
      · omega

/-- Sum of weights over all words, with the low-bit decomposition. -/
def wordSum : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | k+1, f => wordSum k (fun x => f (3*x) + f (3*x+1))

private theorem lo {x k : Nat} (h : Word k x) : Word (k+1) (3*x) := by
  rw [Word, show 3*x / 3 = x by omega]
  exact ⟨h, by omega⟩

private theorem hi {x k : Nat} (h : Word k x) : Word (k+1) (3*x+1) := by
  rw [Word, show (3*x+1) / 3 = x by omega]
  exact ⟨h, by omega⟩

theorem wordSum_mono {k : Nat} {f g : Nat → Nat}
    (h : ∀ x, Word k x → f x ≤ g x) : wordSum k f ≤ wordSum k g := by
  induction k generalizing f g with
  | zero => exact h 0 rfl
  | succ k ih =>
    rw [wordSum, wordSum]
    exact ih fun _ hx => Nat.add_le_add (h _ (lo hx)) (h _ (hi hx))

theorem wordSum_strict {k : Nat} {f g : Nat → Nat}
    (h : ∀ x, Word k x → f x ≤ g x)
    {d : Nat} (hd : Word k d) (hlt : f d < g d) :
    wordSum k f < wordSum k g := by
  induction k generalizing f g d with
  | zero =>
    rw [Word] at hd
    subst d
    exact hlt
  | succ k ih =>
    rw [wordSum, wordSum]
    rw [Word] at hd
    apply ih (fun _ hx => Nat.add_le_add (h _ (lo hx)) (h _ (hi hx))) hd.1
    have h₀ := h _ (lo hd.1)
    have h₁ := h _ (hi hd.1)
    have he : d = 3*(d/3) ∨ d = 3*(d/3)+1 := by omega
    rcases he with he | he <;> rw [he] at hlt <;> omega

theorem wordSum_ones (k : Nat) : wordSum k (fun _ => 1) = 2 ^ k := by
  suffices hh : ∀ n : Nat, wordSum k (fun _ => n) = 2^k * n by
    simpa using hh 1
  induction k with
  | zero => intro n; simp [wordSum]
  | succ k ih =>
    intro n
    rw [wordSum, ih (n+n), Nat.pow_succ, Nat.mul_assoc, Nat.two_mul]

theorem wordSum_le_pow {k : Nat} {f : Nat → Nat}
    (hf : ∀ x, Word k x → f x ≤ 1) : wordSum k f ≤ 2 ^ k := by
  rw [← wordSum_ones]
  exact wordSum_mono hf

theorem wordSum_lt_pow {k : Nat} {f : Nat → Nat}
    (hf : ∀ x, Word k x → f x ≤ 1) (hz : f 0 = 0) : wordSum k f < 2 ^ k := by
  rw [← wordSum_ones]
  exact wordSum_strict hf (word_zero k) (by omega)

theorem wordSum_ge_of_mem {k d : Nat} (f : Nat → Nat) (hd : Word k d) :
    f d ≤ wordSum k f := by
  induction k generalizing f d with
  | zero =>
    rw [Word] at hd
    subst d
    exact Nat.le_refl _
  | succ k ih =>
    rw [wordSum]
    rw [Word] at hd
    apply Nat.le_trans _ (ih _ hd.1)
    have he : d = 3*(d/3) ∨ d = 3*(d/3)+1 := by omega
    rcases he with he | he <;> conv => lhs; rw [he]
    all_goals omega

/-- The same sum, grouping the two high digits instead. -/
theorem wordSum_high (k : Nat) (f : Nat → Nat) :
    wordSum (k+1) f = wordSum k (fun x => f x + f (x + 3^k)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [wordSum, ih, wordSum]
    apply congrArg (wordSum k)
    funext x
    rw [Nat.pow_succ, Nat.mul_add]
    rw [show 3 * x + 3 * 3^k = 3 * x + 3^k * 3 by omega,
        show 3*x + 3^k * 3 + 1 = 3*x + 1 + 3^k * 3 by omega]
    omega

theorem balance {k : Nat} {f g : Nat → Nat}
    (h : ∀ x, Word k x → f (3*x)+f (3*x+1) ≤ g x + g (x+3^k))
    (hc : wordSum (k+1) g ≤ wordSum (k+1) f) :
    ∀ x, Word k x → f (3*x)+f (3*x+1) = g x + g (x+3^k) := by
  rw [wordSum_high k g, wordSum] at hc
  intro x hx
  apply Nat.le_antisymm (h x hx)
  apply Nat.le_of_not_lt
  intro hs
  exact Nat.not_lt_of_ge hc (wordSum_strict (k:=k) (f:=fun y => f (3*y)+f (3*y+1)) (g:=fun y => g y + g (y+3^k)) h hx hs)

theorem balance_all {k : Nat} {f g : Nat → Nat}
    (h : ∀ x, f (3*x)+f (3*x+1) ≤ g x + g (x+3^k))
    (hc : wordSum (k+1) g ≤ wordSum (k+1) f) :
    ∀ x, Word k x → f (3*x)+f (3*x+1) = g x + g (x+3^k) :=
  balance (fun x _ => h x) hc

theorem balance_strict {k : Nat} {f g : Nat → Nat}
    (h : ∀ x, Word k x → f (3*x)+f (3*x+1) ≤ g x + g (x+3^k))
    (h0 : f 0 + f 1 < g 0 + g (3^k)) : wordSum (k+1) f < wordSum (k+1) g := by
  apply Nat.lt_of_not_ge
  intro hc
  have he := balance h hc 0 (word_zero k)
  simp only [Nat.mul_zero, Nat.zero_add] at he
  omega

end Cantor

/-! ## Part 2 · Digits -/

namespace Cantor

def Dig (d : Nat) : Prop := ∃ k, Word k d

def Good (m : Nat) : Prop := 0 < m ∧ ∃ n, 0 < n ∧ Dig n ∧ Dig (m*n)

def Low (m : Nat) : Prop := ∃ s a : Nat, m = 3^s * (3*a+1)

theorem low_three (m : Nat) : Low (3*m) ↔ Low m := by
  constructor
  · rintro ⟨s,a,h⟩
    cases s with
    | zero => simp at h; omega
    | succ s =>
      rw [Nat.pow_succ', Nat.mul_assoc] at h
      exact ⟨s, a, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h⟩
  · rintro ⟨s,a,h⟩
    exact ⟨s+1, a, by rw [Nat.pow_succ', Nat.mul_assoc, h]⟩

theorem low_shift (s m : Nat) : Low (3^s*m) ↔ Low m := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.pow_succ', Nat.mul_assoc, low_three, ih]

theorem low_one (m : Nat) : Low (3*m+1) :=
  ⟨0,m,by simp⟩

theorem low_unit {m : Nat} (h : m%3 ≠ 0) : Low m ↔ m%3 = 1 := by
  constructor
  · rintro ⟨s,a,he⟩
    cases s with
    | zero => simp at he; omega
    | succ s =>
      rw [Nat.pow_succ', Nat.mul_assoc] at he
      omega
  · intro hm
    exact ⟨0,m/3,by simp; omega⟩

theorem low_two (m : Nat) : ¬ Low (3*m+2) := by
  rw [low_unit (by omega)]
  omega

theorem low_pos {m : Nat} (h : Low m) : 0 < m := by
  obtain ⟨s,a,rfl⟩ := h
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem low_zero : ¬ Low 0 := fun h => (Nat.lt_irrefl 0) (low_pos h)


theorem word_bound {k n : Nat} (h : Word k n) : 2*n < 3^k := by
  induction k generalizing n with
  | zero => simp [Word] at h; simp [h]
  | succ k ih =>
    rw [Word] at h
    have := ih h.1
    rw [Nat.pow_succ']
    omega

theorem word_append {k l x y : Nat} (hx : Word k x) (hy : Word l y) :
    Word (k+l) (x+3^k*y) := by
  induction k generalizing x with
  | zero =>
    simp [Word] at hx
    simpa [hx]
  | succ k ih =>
    rw [Word] at hx
    rw [Nat.succ_add, Word, Nat.pow_succ', Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left]
    exact ⟨ih hx.1, hx.2⟩

theorem word_singleton {b : Nat} (hb : b ≤ 1) : Word 1 b := by
  change b / 3 = 0 ∧ b % 3 ≤ 1
  omega

theorem word_snoc {k n b : Nat} (h : Word k n) (hb : b ≤ 1) :
    Word (k+1) (n+3^k*b) :=
  word_append h (word_singleton hb)

theorem word_repunit (k : Nat) : Word k ((3^k-1)/2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < 3^k := Nat.pow_pos (by decide)
    have h := word_snoc ih (Nat.le_refl 1)
    rw [Nat.pow_succ', show (3*3^k-1)/2 = (3^k-1)/2 + 3^k * 1 by omega]
    exact h

theorem dig_append {k x y : Nat} (hx : Word k x) (hy : Dig y) :
    Dig (x+3^k*y) := by
  obtain ⟨l,h⟩ := hy
  exact ⟨k+l,word_append hx h⟩

theorem dig_div {n : Nat} (hn : Dig n) : Dig (n / 3) := by
  obtain ⟨k,h⟩ := hn
  cases k with
  | zero => simp [Word] at h; subst n; exact ⟨0,rfl⟩
  | succ k => rw [Word] at h; exact ⟨k,h.1⟩

theorem dig_shift (s n : Nat) : Dig (3^s*n) ↔ Dig n := by
  constructor
  · intro hn
    induction s with
    | zero => simpa using hn
    | succ s ih =>
      rw [Nat.pow_succ', Nat.mul_assoc] at hn
      have h := dig_div hn
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at h
      exact ih h
  · intro hn
    simpa using dig_append (word_zero s) hn

theorem good_shift (s m : Nat) : Good (3^s*m) ↔ Good m := by
  simp only [Good, Nat.mul_assoc (3^s) m, dig_shift, Nat.mul_pos_iff_of_pos_left (Nat.pow_pos (by decide : 0 < 3))]

theorem dig_low {n : Nat} (hn : 0 < n) (hd : Dig n) : Low n := by
  obtain ⟨k,h⟩ := hd
  induction k generalizing n with
  | zero => simp [Word] at h; omega
  | succ k ih =>
    rw [Word] at h
    by_cases h0 : n%3 = 0
    · have h' := (low_three _).mpr (ih (n:=n/3) (by omega) h.1)
      rwa [show 3*(n/3) = n by omega] at h'
    · exact (low_unit h0).mpr (by omega)

theorem low_cancel_unit {m n : Nat} (hn : n%3 = 1) (h : Low (m*n)) : Low m := by
  obtain ⟨s,a,he⟩ := h
  induction s generalizing m with
  | zero =>
    have hm : m*n%3 = 1 := by simp at he; omega
    rw [Nat.mul_mod, hn, Nat.mul_one, Nat.mod_mod] at hm
    exact (low_unit (by omega)).mpr hm
  | succ s ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at he
    have hm : m*n%3 = 0 := by omega
    rw [Nat.mul_mod, hn, Nat.mul_one, Nat.mod_mod] at hm
    have eq : m = 3*(m/3) := by omega
    rw [eq, Nat.mul_assoc] at he
    exact eq.symm ▸ (low_three _).mpr (ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he))

theorem good_low {m : Nat} (h : Good m) : Low m := by
  obtain ⟨hm,n,hn,hd,hp⟩ := h
  have hl := dig_low (Nat.mul_pos hm hn) hp
  obtain ⟨s,a,he⟩ := dig_low hn hd
  rw [he, Nat.mul_left_comm, low_shift] at hl
  exact low_cancel_unit (by omega) hl

theorem dig_below {n k : Nat} (hd : Dig n) (h : n < 3^k) : 2*n < 3^k := by
  induction k generalizing n with
  | zero => simp at h; simp [h]
  | succ k ih =>
    rw [Nat.pow_succ'] at h ⊢
    have := ih (dig_div hd) (by omega)
    obtain ⟨l,hl⟩ := hd
    cases l with
    | zero => simp [Word] at hl; omega
    | succ l => rw [Word] at hl; omega

theorem dig_scale {n : Nat} (hn : 0 < n) (hd : Dig n) :
    ∃ j : Nat, 3^j ≤ n ∧ 2*n < 3^(j+1) := by
  obtain ⟨k,hk⟩ := hd
  have h := word_bound hk
  suffices ∀ k : Nat, n < 3^k → ∃ j : Nat, 3^j ≤ n ∧ 2*n < 3^(j+1) from
    this k (by omega)
  intro k'
  induction k' with
  | zero => simp; omega
  | succ j ih =>
    intro hlt
    by_cases hj : n < 3^j
    · exact ih hj
    · exact ⟨j, by omega, dig_below ⟨k,hk⟩ hlt⟩

theorem gap {k m : Nat} (hl : 3*3^k ≤ 2*m) (hu : m ≤ 2*3^k) : ¬Good m := by
  rintro ⟨_, n, hn, hd, hp⟩
  obtain ⟨j,hj,hj'⟩ := dig_scale hn hd
  have lo : 3^(k+(j+1)) ≤ 2*(m*n) := by
    rw [Nat.pow_add, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (3^k) 3, ← Nat.mul_assoc]
    exact Nat.mul_le_mul hl hj
  have hi : m*n < 3^(k+(j+1)) := by
    rw [Nat.pow_add]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n hu)
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hj' (Nat.pow_pos (by decide))
  exact Nat.not_lt_of_ge lo (dig_below hp hi)

/-- Remove the trailing zeros of a multiplier in the first interval.
The bound on the witness length is monotone in the scale. -/
theorem band_reduce
    (seed : ∀ {k m : Nat}, 3^(k+1) < m → 2*m < 3*3^(k+1) → m%3=1 →
       ∃ n, 0<n ∧ n%3=1 ∧ Dig n ∧ Dig (m*n) ∧ n < 3^(2^(k+1)-1))
    {k m : Nat} (hk : k>0) (hl : 3^k ≤ m) (hr : 2*m < 3*3^k) (unit : Low m) :
    ∃ n, 0<n ∧ n%3=1 ∧ Dig n ∧ Dig (m*n) ∧ n < 3^(2^k-1) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases he : 3^(k+1) = m
    · have h1 : Dig 1 := ⟨1,word_singleton (Nat.le_refl 1)⟩
      refine ⟨1, by decide, by decide, h1, ?_, ?_⟩
      · rw [← he, Nat.mul_one]
        simpa using (dig_shift (k+1) 1).mpr h1
      · have hb : 2^1 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 3^1 ≤ 3^(2^(k+1)-1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    by_cases hu : m%3 = 0
    · have hpos : k>0 := by
        cases k with
        | zero => simp at hl hr he; omega
        | succ k => omega
      have hm : m = 3*(m/3) := by omega
      rw [hm, low_three] at unit
      rw [Nat.pow_succ'] at hl hr
      obtain ⟨n,hn,hu',hd,hp,hb⟩ := ih (m:=m/3) hpos (by omega) (by omega) unit
      refine ⟨n,hn,hu',hd,?_,?_⟩
      · rw [hm, Nat.mul_assoc]
        exact (dig_shift 1 _).mpr hp
      · exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide)
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) 1))
    · exact seed (by omega) hr ((low_unit hu).mp unit)

end Cantor

/-! ## Part 3 · Cone -/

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

/-! ## Part 4 · Band -/

/-!
The first band by growth from a fresh source.
A marked word only needs a witness for its carry equation and the three
inequalities. No reachability closure or choice of representatives is needed.
-/
namespace Cantor
namespace Growth
variable {h m c d x i k : Nat}

def Realized (m i c : Nat) : Prop :=
  ∃ r n z : Nat, 0 < r ∧ r ≤ i ∧ n % 3 = 1 ∧ Word r n ∧ Word r z ∧
    m*n = z + 3^r*c

def Mark (h m i d : Nat) : Prop :=
  ∃ c, Safe h m d c ∧ Realized m i c

open Classical in
noncomputable def flag (h m i d : Nat) : Nat := if Mark h m i d then 1 else 0

theorem yes (p : Mark h m i d) : flag h m i d = 1 := if_pos p
theorem no (p : ¬Mark h m i d) : flag h m i d = 0 := if_neg p

theorem no_zero (h m i : Nat) : flag h m i 0 = 0 := by
  apply no
  rintro ⟨_,s,_⟩
  exact Nat.lt_irrefl _ s.nonzero

theorem source (B : BandData h m) (i : Nat) : flag h m (i+1) h = 1 := by
  have hm := B.unit
  apply yes
  exact ⟨m/3,B.start,1,1,1,by decide,by omega,rfl,word_singleton (Nat.le_refl _),
    word_singleton (Nat.le_refl _),by rw [Nat.mul_one, Nat.pow_one]; omega⟩

theorem extend {a b c' : Nat} (R : Realized m i c)
    (ha : a ≤ 1) (hb : b ≤ 1) (e : c+m*a=b+3*c') :
    Realized m (i+1) c' := by
  obtain ⟨r,n,z,rp,ri,nu,wn,wz,eq⟩ := R
  refine ⟨r+1,n+3^r*a,z+3^r*b,by omega,by omega,?_,
    word_snoc wn ha,word_snoc wz hb,?_⟩
  · cases r with
    | zero => omega
    | succ r => rw [Nat.pow_succ', Nat.mul_assoc]; omega
  · rw [Nat.mul_add, eq, Nat.mul_left_comm m (3^r) a, Nat.pow_succ]
    have w := congrArg (fun y : Nat => 3^r*y) e
    dsimp only at w
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (3^r) 3] at w
    omega

theorem out {a : Nat} (B : BandData h m) (S : Safe h m d c) (R : Realized m i c)
    (hd : d%3 ≤ 1) (dx : d/3 = x) (hx : x > 0) (A : Allows d c a) :
    flag h m (i+1) (x+h*a) = 1 := by
  obtain ⟨b,c',ab,bb,eq,t⟩ := advance B S hd dx hx A
  exact yes ⟨c', t, extend R ab bb eq⟩

theorem out_one (B : BandData h m) (hd : d%3 ≤ 1) (dx : d/3 = x)
    (hx : x > 0) (p : Mark h m i d) :
    1 ≤ flag h m (i+1) x + flag h m (i+1) (x+h) := by
  obtain ⟨c,S,R⟩ := p
  rcases allows_one d c with A | A
  · have := out B S R hd dx hx A
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  · have := out B S R hd dx hx A
    rw [Nat.mul_one] at this
    omega

theorem out_pair (B : BandData h m) (hx : x > 0)
    (p : Mark h m i (3*x)) (q : Mark h m i (3*x+1)) :
    2 ≤ flag h m (i+1) x + flag h m (i+1) (x+h) := by
  obtain ⟨u,U,R⟩ := p
  obtain ⟨v,V,T⟩ := q
  rcases allows_pair B U V with ⟨a,b⟩ | ⟨a,b⟩ <;>
    have h₁ := out B U R (by omega) (by omega) hx a <;>
    have h₂ := out B V T (by omega) (by omega) hx b <;>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h₁ h₂ <;> omega

theorem grows (B : BandData (3^k) m) (hn : ¬Mark (3^k) m i 1) :
    wordSum (k+1) (flag (3^k) m i) < wordSum (k+1) (flag (3^k) m (i+1)) := by
  apply balance_strict
  · intro x _
    by_cases hz : x = 0
    · simp [hz, no_zero, no hn]
    have hx : 0 < x := by omega
    by_cases p : Mark (3^k) m i (3*x)
    · rw [yes p]
      by_cases q : Mark (3^k) m i (3*x+1)
      · rw [yes q]; exact out_pair B hx p q
      · rw [no q]; exact out_one B (by omega) (by omega) hx p
    · rw [no p]
      by_cases q : Mark (3^k) m i (3*x+1)
      · rw [yes q]; exact out_one B (by omega) (by omega) hx q
      · rw [no q]; exact Nat.zero_le _
  · rw [no_zero, no hn, source B, no_zero]
    decide

theorem target (B : BandData (3^k) m) :
    ∃ i < 2^(k+1), Mark (3^k) m i 1 := by
  apply Classical.byContradiction
  intro hn
  have lower (i : Nat) (hi : i ≤ 2^(k+1)) :
      i ≤ wordSum (k+1) (flag (3^k) m i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have s := grows (i:=i) B (fun p => hn ⟨i,hi,p⟩)
      exact Nat.lt_of_le_of_lt (ih (by omega)) s
  have cap := wordSum_lt_pow (k:=k+1) (f:=flag (3^k) m (2^(k+1)))
    (by intro x _; unfold flag; split <;> omega) (no_zero _ _ _)
  exact Nat.not_lt_of_ge (lower _ (Nat.le_refl _)) cap

theorem seed {k m : Nat} (hl : 3^(k+1) < m) (hr : 2*m < 3*3^(k+1)) (hu : m%3=1) :
    ∃ n, 0<n ∧ n%3=1 ∧ Dig n ∧ Dig (m*n) ∧ n < 3^(2^(k+1)-1) := by
  rw [Nat.pow_succ] at hl hr
  have B : BandData (3^k) m := ⟨Nat.pow_pos (by decide), by omega, by omega, hu⟩
  obtain ⟨i, il, c, S, r, n, z, _, ri, nu, wn, wz, e⟩ := target B
  have ce := S.one B
  subst c
  refine ⟨n,by omega,nu,⟨r,wn⟩,?_,?_⟩
  · rw [e]
    exact dig_append wz ⟨1,word_singleton (Nat.le_refl _)⟩
  · have pw := Nat.pow_le_pow_right (by decide : 0 < 3) (show r ≤ 2^(k+1)-1 by omega)
    have := word_bound wn
    omega

end Growth
end Cantor

namespace Cantor
theorem bounded_witness {k m : Nat} (hk : k > 0) (hl : 3^k ≤ m) (hr : 2*m < 3*3^k)
    (hu : Low m) :
    ∃ n, 0<n ∧ n%3=1 ∧ Dig n ∧ Dig (m*n) ∧ n < 3^(2^k-1) :=
  band_reduce (@Growth.seed) hk hl hr hu

theorem band {k m : Nat} (hl : 3^k ≤ m) (hr : 2*m < 3*3^k) : Good m ↔ Low m := by
  refine ⟨good_low, fun hu => ?_⟩
  have pm := low_pos hu
  cases k with
  | zero =>
    simp at hr
    have e : m = 1 := by omega
    subst m
    have h1 : Dig 1 := ⟨1,word_singleton (Nat.le_refl 1)⟩
    exact ⟨pm,1,by decide,h1,by simpa using h1⟩
  | succ k =>
    obtain ⟨n, pn, _, dn, dp, _⟩ := bounded_witness (by omega) hl hr hu
    exact ⟨pm,n,pn,dn,dp⟩
end Cantor

/-! ## Part 5 · Counting -/

/-!
Integer form of the counting theorem. `count P n` counts 1 through n.
All divisions are on natural numbers. The proof uses no real analysis.
-/
namespace Cantor

open Classical in
noncomputable def hit (P : Nat → Prop) (n : Nat) := if P n then 1 else 0

noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count P n + hit P (n+1)

theorem hit_congr {P R : Nat → Prop} {a b : Nat} (h : P a ↔ R b) :
    hit P a = hit R b := by
  by_cases hp : P a
  · rw [hit, hit, if_pos hp, if_pos (h.mp hp)]
  · rw [hit, hit, if_neg hp, if_neg (mt h.mpr hp)]

theorem count_succ (P : Nat → Prop) (n : Nat) :
    count P (n+1) = count P n + hit P (n+1) := rfl

theorem count_ge {P : Nat → Prop} {a b : Nat} (h : a ≤ b) :
    count P a ≤ count P b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · simp [h']
    · have := ih (by omega)
      rw [count]
      omega

theorem count_le {P R : Nat → Prop} (h : ∀ i, P i → R i) (n : Nat) :
    count P n ≤ count R n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, count]
    apply Nat.add_le_add ih
    unfold hit
    split
    · next hp => simp [h _ hp]
    · exact Nat.zero_le _

theorem count_agree {P R : Nat → Prop} {a b : Nat} (h : a ≤ b)
    (e : ∀ i, a < i → i ≤ b → (P i ↔ R i)) :
    count P b + count R a = count P a + count R b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · rw [h']
    · have t := ih (by omega) (fun i l u => e i l (by omega))
      have c : hit P (b+1) = hit R (b+1) := by
        exact hit_congr (e _ (by omega) (Nat.le_refl _))
      rw [count_succ P b, count_succ R b]
      omega

theorem count_flat {P : Nat → Prop} {a b : Nat} (h : a ≤ b)
    (e : ∀ i, a < i → i ≤ b → ¬P i) :
    count P b = count P a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · rw [h']
    · have t := ih (by omega) (fun i l u => e i l (by omega))
      rw [count, hit, if_neg (e _ (by omega) (Nat.le_refl _)), t, Nat.add_zero]

def ones (n : Nat) : Nat :=
  if n = 0 then 0 else ones (n/3) + if n%3 = 1 then 1 else 0
termination_by n
decreasing_by omega

@[simp] theorem ones_zero : ones 0 = 0 := by rw [ones]; rfl

theorem ones_push (m r : Nat) (hr : r < 3) :
    ones (3*m+r) = ones m + if r = 1 then 1 else 0 := by
  rw [ones]
  split
  · next h => simp [show m = 0 by omega, show r = 0 by omega]
  · rw [show (3*m+r)/3 = m by omega, show (3*m+r)%3 = r by omega]

theorem ones_three (m : Nat) : ones (3*m) = ones m := by
  simpa using ones_push m 0 (by decide)

theorem ones_step (n : Nat) :
    2 * hit Low (n+1) + ones n = 1 + ones (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have cases3 : n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 := by omega
    generalize n/3 = m at cases3
    rcases cases3 with h | h | h <;> subst n
    · rw [ones_three, ones_push m 1 (by decide), hit, if_pos (low_one m), if_pos rfl]
      omega
    · rw [show 3*m+1+1 = 3*m+2 by omega, ones_push m 1 (by decide),
          ones_push m 2 (by decide), hit, if_neg (low_two m), if_pos rfl, if_neg (by decide : ¬ (2:Nat) = 1)]
      omega
    · rw [show 3*m+2+1 = 3*(m+1) by omega, ones_push m 2 (by decide), ones_three]
      rw [hit_congr (P := Low) (R := Low) (low_three (m+1))]
      simpa only [if_neg (by decide : ¬(2:Nat) = 1), Nat.add_zero]
        using ih m (by omega)

theorem count_low (n : Nat) : 2 * count Low n = n + ones n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := ones_step n
    rw [count]
    omega

theorem ones_bound {n k : Nat} (h : n < 3^k) : ones n ≤ k := by
  induction k generalizing n with
  | zero => simp at h; simp [h]
  | succ k ih =>
    rw [Nat.pow_succ'] at h
    have := ih (n := n/3) (by omega)
    rw [ones]
    split
    · omega
    · split <;> omega


theorem pow3_pos (k : Nat) : 0 < 3^k := Nat.pow_pos (by decide)

theorem ones_shift {r k : Nat} (hr : r < 3^k) :
    ones (3^k+r) = 1 + ones r := by
  induction k generalizing r with
  | zero =>
    simp at hr
    subst r
    simpa using ones_push 0 1 (by decide)
  | succ k ih =>
    rw [Nat.pow_succ'] at hr ⊢
    have e := ih (r := r/3) (by omega)
    rw [show 3 * 3^k+r = 3*(3^k+r/3)+r%3 by omega, ones_push _ _ (by omega)]
    have t := ones_push (r/3) (r%3) (by omega)
    rw [Nat.div_add_mod] at t
    omega

theorem ones_prior (k : Nat) : ones (3^k-1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := pow3_pos k
    rw [Nat.pow_succ', show 3*3^k-1 = 3*(3^k-1)+2 by omega,
      ones_push _ _ (by omega), ih]
    rfl

theorem ones_twice (k : Nat) : ones (2*3^k) = 0 := by
  induction k with
  | zero => simpa using ones_push 0 2 (by decide)
  | succ k ih =>
    rw [Nat.pow_succ', show 2*(3*3^k) = 3*(2*3^k) by omega, ones_three, ih]

/-- Last integer below 3^k / 2. -/
def half (k : Nat) : Nat := 3^k/2

theorem half_exact (k : Nat) : 2*half k + 1 = 3^k := by
  unfold half
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ']; omega

theorem half_next (k : Nat) : half (k+1) = 3^k + half k := by
  have t := half_exact (k+1)
  have := half_exact k
  rw [Nat.pow_succ'] at t
  omega

theorem ones_half (k : Nat) : ones (half k) = k := by
  induction k with
  | zero => simp [half]
  | succ k ih =>
    have := half_exact k
    rw [half_next, ones_shift (by omega), ih]
    omega

/-- The only information about the carry argument needed for the count. -/
def FirstBand : Prop := ∀ {k m : Nat}, 3^k ≤ m → 2*m < 3*3^k → (Good m ↔ Low m)

section Main

theorem count_prefix (band : FirstBand) {k r : Nat} (hr : 2*r < 3^k) :
    2*count Good (3^k+r) = 2*count Good (3^k-1) + 2 + r + ones r := by
  have a := count_low (3^k-1)
  have b := count_low (3^k+r)
  rw [ones_prior] at a
  rw [ones_shift (by omega)] at b
  have e := count_agree (P := Good) (R := Low)
    (show 3^k-1 ≤ 3^k+r by omega) (fun i l u => band (k := k) (by omega) (by omega))
  omega

theorem count_band (band : FirstBand) (k : Nat) :
    4*count Good (half (k+1)) = 4*count Good (3^k-1) + 3^k + 2*k + 3 := by
  have := half_exact k
  have e := count_prefix band (k := k) (r := half k) (by omega)
  rw [ones_half] at e
  rw [half_next]
  omega

theorem count_prior_lower (band : FirstBand) (k : Nat) :
    3^k + 2*k*(k+2) ≤ 8*count Good (3^k-1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := half_exact (k+1)
    have h := count_ge (P := Good) (show half (k+1) ≤ 3^(k+1)-1 by omega)
    have t := count_band band k
    rw [Nat.pow_succ'] at h ⊢
    have e : 2*(k+1)*(k+1+2) = 2*k*(k+2)+4*k+6 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    rw [e]
    omega

theorem count_lower_scale (band : FirstBand) {k n : Nat} (l : 3^k ≤ n) (u : n < 3*3^k) :
    n + 6 + 2*k*(k+2) ≤ 8*count Good n := by
  have prev := count_prior_lower band k
  by_cases cut : 2*n < 3*3^k
  · have e := count_prefix band (k := k) (r := n-3^k) (by omega)
    rw [Nat.add_sub_of_le l] at e
    omega
  · have hh := half_exact (k+1)
    rw [Nat.pow_succ'] at hh
    have := count_ge (P := Good) (show half (k+1) ≤ n by omega)
    have t := count_band band k
    omega

theorem choose_scale (n : Nat) (hn : 0 < n) :
    ∃ k : Nat, 3^k ≤ n ∧ n < 3*3^k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨0, by simp [h], by simp [h]⟩
    obtain ⟨k,l,u⟩ := ih (by omega)
    by_cases h' : n+1 < 3*3^k
    · exact ⟨k, by omega, h'⟩
    exact ⟨k+1, by rw [Nat.pow_succ']; omega, by rw [Nat.pow_succ']; omega⟩

theorem count_lower (band : FirstBand) (n : Nat) (hn : 0 < n) :
    n+1 ≤ 8 * count Good n := by
  obtain ⟨k,l,u⟩ := choose_scale n hn
  have := count_lower_scale band l u
  omega


theorem ones_right {k n : Nat} (l : 2*3^k ≤ n) (u : n < 3*3^k) : ones n ≤ k := by
  induction k generalizing n with
  | zero =>
    simp at l u
    rw [show n = 2 by omega]
    exact Nat.le_of_eq (by simpa using ones_twice 0)
  | succ k ih =>
    rw [Nat.pow_succ'] at l u
    have := ih (n := n/3) (by omega) (by omega)
    rw [ones]
    split
    · omega
    · split <;> omega

theorem count_gap (k : Nat) : count Good (2*3^k) = count Good (half (k+1)) := by
  have hh := half_exact (k+1)
  rw [Nat.pow_succ'] at hh
  exact count_flat (by omega) (fun _ hl hu => gap (by omega) hu)

theorem count_incr {a b : Nat} (h : a ≤ b) :
    count Good b + count Low a ≤ count Good a + count Low b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · simp [h']
    · have t := ih (by omega)
      have v : hit Good (b+1) ≤ hit Low (b+1) := by
        unfold hit
        split
        · next hg => simp [good_low hg]
        · exact Nat.zero_le _
      rw [count_succ Good b, count_succ Low b]
      omega



/-- Exact three-point identity after clearing denominators. -/
theorem exact_three (band : FirstBand) (k : Nat) :
    4*count Good (2*3^k) + 1 = 4*count Good (3^k) + 3^k + 2*k := by
  have t := count_prefix band (k := k) (r := 0) (pow3_pos k)
  simp only [Nat.add_zero, ones_zero] at t
  have c := count_band band k
  rw [count_gap]
  omega

/-- At scale Q the ratio at 3Q/2 exceeds the lesser of the ratios
at Q and 2Q by at least 1/12. The inequality is cleared by 12Q. -/
theorem oscillation (band : FirstBand) {k : Nat} (hk : 0 < k) :
    3^k + 6*min (2*count Good (3^k)) (count Good (2*3^k)) ≤
      8*count Good (half (k+1)) := by
  have t := exact_three band k
  rw [← count_gap]
  omega

/-- A direct failure of the Cauchy criterion at precision 1/12 on every
tail of the ordinary sequence indexed by positive integers. -/
theorem tail_separation (band : FirstBand) (N : Nat) :
    ∃ a b : Nat, N < a ∧ N < b ∧
      a*b + 12*(a*count Good b) ≤ 12*(b*count Good a) := by
  let k := N+1
  have large (j : Nat) : j < 3^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ']; omega
  have l := large k
  have lk : N < k := Nat.lt_succ_self N
  have ha := half_exact (k+1)
  rw [Nat.pow_succ'] at ha
  have t := oscillation band (k := k) (by omega)
  let a := half (k+1)
  let b := 3^k
  have ha' : 2*a+1 = 3*b := ha
  have step {r : Nat} (h : b+6*r ≤ 8*count Good a) :
      a*b+6*(a*r) ≤ 12*(b*count Good a) := by
    have e := Nat.mul_le_mul_left a h
    have v := Nat.mul_le_mul_right (count Good a) (show 8*a ≤ 12*b by omega)
    rw [Nat.mul_add, Nat.mul_left_comm a 6 r, Nat.mul_left_comm a 8] at e
    rw [Nat.mul_assoc, Nat.mul_assoc 12] at v
    exact Nat.le_trans e v
  have hn : N < b := Nat.lt_trans lk l
  have hn' : N < a := by omega
  change b + 6*min (2*count Good b) (count Good (2*b)) ≤ 8*count Good a at t
  by_cases e : 2*count Good b ≤ count Good (2*b)
  · rw [Nat.min_eq_left e] at t
    have u := step t
    rw [Nat.mul_left_comm a 2] at u
    exact ⟨a, b, hn', hn, by omega⟩
  · rw [Nat.min_eq_right (by omega)] at t
    have u := step t
    refine ⟨a, 2*b, hn', by omega, ?_⟩
    rw [Nat.mul_left_comm a 2, Nat.mul_assoc 2 b]
    omega

end Main

/-- Passes the two elementary obstructions. -/
def Candidate (m : Nat) : Prop :=
  Low m ∧ ∀ k : Nat, 3*3^k ≤ 2*m → 2*3^k < m

def Sporadic (m : Nat) : Prop := Candidate m ∧ ¬ Good m

theorem good_candidate {m : Nat} (h : Good m) : Candidate m := by
  refine ⟨good_low h, fun k hl => ?_⟩
  by_cases hu : m ≤ 2*3^k
  · exact False.elim (gap hl hu h)
  · omega

theorem count_candidate (n : Nat) :
    count Candidate n = count Good n + count Sporadic n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ, count_succ, count_succ, ih]
    by_cases h : Good (n+1)
    · simp [hit, h, good_candidate h, Sporadic, Nat.add_right_comm]
    · have he := hit_congr (P := Candidate) (R := Sporadic) (a := n+1) (b := n+1)
        (show Candidate (n+1) ↔ Sporadic (n+1) from ⟨fun c => ⟨c,h⟩, And.left⟩)
      have hz : hit Good (n+1) = 0 := by simp [hit,h]
      omega

theorem candidate_low {k m : Nat} (l : 2*3^k < m) (u : m ≤ half (k+2)) :
    Candidate m ↔ Low m := by
  refine ⟨And.left, fun h => ⟨h, fun j e => ?_⟩⟩
  by_cases t : j ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) t
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ j by omega)
    have hh := half_exact (k+2)
    rw [Nat.pow_succ'] at hh
    omega

theorem candidate_truncate {k n : Nat} (u : n ≤ 2*3^k) :
    count Candidate n = count Candidate (min n (half (k+1))) := by
  have hh := half_exact (k+1)
  rw [Nat.pow_succ'] at hh
  refine count_flat (by omega) (fun i l r c => ?_)
  have := c.2 k (by omega)
  omega

theorem candidate_interval {k n : Nat} (l : 2*3^k ≤ n) (u : n ≤ 6*3^k) :
    count Candidate n + count Low (2*3^k) =
      count Candidate (2*3^k) + count Low (min n (half (k+2))) := by
  have hh := half_exact (k+2)
  rw [Nat.pow_succ', Nat.pow_succ'] at hh
  rw [candidate_truncate (k := k+1) (by rw [Nat.pow_succ']; omega : n ≤ 2*3^(k+1))]
  exact count_agree (a := 2*3^k) (b := min n (half (k+2))) (by omega)
    (fun _ hl hu => candidate_low hl (by omega))

theorem candidate_base (k : Nat) :
    8*count Candidate (2*3^k) = 5*3^k + 1 + 2*(k+1)^2 := by
  induction k with
  | zero =>
    have c1 : Candidate 1 := by
      refine ⟨low_one 0, fun j h => ?_⟩
      have := pow3_pos j
      omega
    have c2 : ¬ Candidate 2 := fun c => low_two 0 c.1
    change 8*count Candidate (1+1) = 8
    rw [count_succ, count_succ]
    simp [count, hit, c1, c2]
  | succ k ih =>
    have hh := half_exact (k+2)
    rw [Nat.pow_succ', Nat.pow_succ'] at hh
    have t := candidate_interval (k := k) (n := 2*3^(k+1))
      (by rw [Nat.pow_succ']; omega) (by rw [Nat.pow_succ']; omega)
    rw [Nat.min_eq_right (by rw [Nat.pow_succ']; omega)] at t
    have b := count_low (half (k+2))
    rw [ones_half] at b
    have a := count_low (2*3^k)
    rw [ones_twice] at a
    have sq : (k+1+1)^2 = (k+1)^2+2*(k+1)+1 := by
      simp only [Nat.pow_two, Nat.mul_succ, Nat.succ_mul]
      omega
    rw [sq]
    rw [Nat.pow_succ'] at t ⊢
    omega

/-- Exact envelope. All unknown contributions occur in `count Sporadic n`. -/
theorem count_envelope {k n : Nat} (l : 2*3^k ≤ n) (u : n ≤ 6*3^k) :
    let m := min n (half (k+2))
    8*(count Good n + count Sporadic n) + 3*3^k =
      4*(m + ones m) + 1 + 2*(k+1)^2 := by
  dsimp only
  rw [← count_candidate]
  have c := candidate_interval l u
  have b := candidate_base k
  have a := count_low (2*3^k)
  rw [ones_twice] at a
  have := count_low (min n (half (k+2)))
  omega

end Cantor

/-! ## Part 6 · Upper -/

/-!
The upper bound uses only the low-digit test and the gap.
For each k the peak is at D = floor (3^(k+1)/2).
The bound is exact for integers passing both elementary tests at D.
-/
namespace Cantor

private theorem peak_step {k n : Nat}
    (h : 12 * count Good (half (k+1)) ≤ 5 * half (k+1) + 3 * (k+1)^2 + 4)
    (l : 2 * 3^k ≤ n) :
    12 * count Good n + half (k+2) ≤ 6 * (n + ones n) + 3 * (k+1)^2 + 1 := by
  have t := count_incr l
  rw [count_gap] at t
  have a := count_low (2 * 3^k)
  rw [ones_twice] at a
  have b := count_low n
  have d := half_exact (k+1)
  have e := half_exact (k+2)
  rw [Nat.pow_succ'] at d
  rw [Nat.pow_succ', Nat.pow_succ'] at e
  omega

private theorem peak_increment (k : Nat) :
    3 * (k+1+1)^2 = 3 * (k+1)^2 + 6 * k + 9 := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem count_peak (k : Nat) :
    12 * count Good (half (k+1)) ≤ 5 * half (k+1) + 3 * (k+1)^2 + 4 := by
  induction k with
  | zero =>
    have h := count_le (P := Good) (R := Low) (fun _ => good_low) (half 1)
    have t := count_low (half 1)
    rw [ones_half] at t
    have d : half 1 = 1 := rfl
    rw [show 0 + 1 = (1:Nat) by rfl]
    omega
  | succ k ih =>
    have d := half_exact (k+2)
    rw [Nat.pow_succ', Nat.pow_succ'] at d
    have t := peak_step (n := half (k+2)) ih (by omega)
    rw [ones_half] at t
    rw [peak_increment]
    rw [show k + 1 + 1 = k + 2 by rfl] at *
    omega

/-- After the gap, the slope bound offsets even the worst digit-count error. -/
private theorem digitSlack (k : Nat) : 12 * k ≤ 3 * 3^k + 7 := by
  cases k with
  | zero => decide
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 3^(k+1) ≥ 3 := by
        rw [Nat.pow_succ]
        have := pow3_pos k
        omega
      rw [Nat.pow_succ 3 (k+1)]
      omega

theorem count_upper_scale {k n : Nat} (l : 3^k ≤ n) (u : n < 3*3^k) :
    12 * count Good n ≤ 5 * n + 3 * (k+1)^2 + 4 := by
  have peak := count_peak k
  by_cases r : 2 * 3^k ≤ n
  · have t := peak_step peak r
    have h := ones_right r u
    have s := digitSlack k
    have d := half_exact (k+2)
    rw [Nat.pow_succ', Nat.pow_succ'] at d
    omega
  by_cases m : half (k+1) ≤ n
  · have t := count_ge (P := Good) (show n ≤ 2 * 3^k by omega)
    rw [count_gap] at t
    omega
  cases k with
  | zero => simp [half] at l m; omega
  | succ k =>
    rw [Nat.pow_succ'] at l
    have t := peak_step (n := n) (count_peak k) (by omega)
    have h := ones_bound (k := k+2) (n:=n) (by rw [Nat.pow_succ']; exact u)
    rw [peak_increment]
    rw [show k + 1 + 1 = k + 2 by rfl] at *
    omega

end Cantor

/-! ## Part 7 · Asymptotic -/

/-! A rational tail bound on the density, entirely in natural numbers. -/

namespace Cantor

private def remainder (k : Nat) := 3 * (k+1)^2 + 4

private theorem remainder_double {k : Nat} (h : 7 ≤ k) :
    remainder (k+1) ≤ 2 * remainder k := by
  simp only [remainder, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have hk := Nat.mul_le_mul_right k h
  omega

private theorem remainder_small {k : Nat} (h : 7 ≤ k) :
    k * remainder k ≤ 3^k := by
  induction h with
  | refl => decide
  | @step k h ih =>
    have h₁ := Nat.mul_le_mul_left (k+1) (remainder_double h)
    change 7 ≤ k at h
    have h₂ := Nat.mul_le_mul_right (remainder k) (show (k+1)*2 ≤ 3*k by omega)
    rw [← Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc 3] at h₂
    rw [Nat.pow_succ']
    exact Nat.le_trans h₁ (Nat.le_trans h₂ (Nat.mul_le_mul_left 3 ih))

/-- For every positive integer m, all n ≥ 3^(max m 7) have
    count Good n / n ≤ 5/12 + 1/(12m). No real arithmetic is used. -/
theorem count_upper_tail {m n : Nat} (hn : 3^(max m 7) ≤ n) :
    12 * m * count Good n ≤ (5 * m + 1) * n := by
  obtain ⟨k, l, u⟩ := choose_scale n (Nat.lt_of_lt_of_le (pow3_pos _) hn)
  have hk : max m 7 ≤ k := by
    apply Nat.le_of_not_lt
    intro he
    have h := Nat.pow_le_pow_right (n:=3) (by decide)
      (show k+1 ≤ max m 7 by omega)
    rw [Nat.pow_succ'] at h
    omega
  have he : m * remainder k ≤ n := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show m ≤ k by omega))
      (Nat.le_trans (remainder_small (by omega)) l)
  have ht := Nat.mul_le_mul_left m (count_upper_scale l u)
  change m * (12 * count Good n) ≤ m * (5*n + 3 * (k+1)^2 + 4) at ht
  rw [Nat.add_assoc, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm m 5] at ht
  rw [Nat.mul_assoc 12, Nat.add_mul, Nat.mul_assoc 5, Nat.one_mul]
  unfold remainder at he
  omega

end Cantor

/-! ## Part 8 · Main -/

/-!
Public interface for Lagarias's Problem 1.10. All constants are natural
numbers.  The conclusions use the actual quotient predicate, not a hypothesis
about an oracle.  The separate upper bound is in Asymptotic.lean.
-/
namespace Cantor

theorem first_interval : FirstBand := fun {_ _} L R => band L R

/-- Prefix formula for any integer in the first interval. -/
theorem prefix_formula {k r : Nat} (hr : 2*r < 3^k) :
    2*count Good (3^k+r) = 2*count Good (3^k-1) + 2 + r + ones r :=
  count_prefix first_interval hr

theorem three_points (k : Nat) :
    4*count Good (2*3^k) + 1 = 4*count Good (3^k) + 3^k + 2*k :=
  exact_three first_interval k

/-- The two bounds on one scale. -/
theorem linear {n k : Nat} (l : 3^k ≤ n) (u : n < 3*3^k) :
    n + 6 + 2*k*(k+2) ≤ 8*count Good n ∧
    12*count Good n ≤ 5*n + 3*(k+1)^2+4 :=
  ⟨count_lower_scale first_interval l u, count_upper_scale l u⟩

/-- Separation by at least 1/12 on every integer tail. -/
theorem separated (N : Nat) :
    ∃ a b : Nat, N < a ∧ N < b ∧
      a*b + 12*(a*count Good b) ≤ 12*(b*count Good a) :=
  tail_separation first_interval N

/-- A necessary condition for a natural density. For positive a,b this
    says C(a)/a < C(b)/b + 1/m, eventually for each positive m. -/
def CauchyRatios (C : Nat → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N : Nat, ∀ a b : Nat, N < a → N < b →
    m*(b*C a) < a*b + m*(a*C b)

theorem no_density : ¬ CauchyRatios (count Good) := by
  intro h
  obtain ⟨N,hn⟩ := h 12 (by decide)
  obtain ⟨a,b,ha,hb,e⟩ := separated N
  exact Nat.not_lt_of_ge e (hn a b ha hb)

/-- Natural-number formulation of the asymptotic bounds and oscillation. -/
theorem problem_1_10 :
    (∀ n : Nat, 0 < n → n+1 ≤ 8*count Good n) ∧
    (∀ m n : Nat, 3^(max m 7) ≤ n → 12*m*count Good n ≤ (5*m+1)*n) ∧
    (∀ N : Nat, ∃ a b : Nat, N < a ∧ N < b ∧
      a*b + 12*(a*count Good b) ≤ 12*(b*count Good a)) :=
  ⟨count_lower first_interval, fun _ _ h => count_upper_tail h, separated⟩

end Cantor

#print axioms Cantor.balance_strict
#print axioms Cantor.Growth.grows
#print axioms Cantor.bounded_witness
#print axioms Cantor.band
#print axioms Cantor.gap
#print axioms Cantor.count_low
#print axioms Cantor.prefix_formula
#print axioms Cantor.count_envelope
#print axioms Cantor.three_points
#print axioms Cantor.linear
#print axioms Cantor.separated
#print axioms Cantor.no_density
#print axioms Cantor.problem_1_10
