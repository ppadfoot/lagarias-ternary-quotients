import Balance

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
