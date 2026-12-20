import CarryGraph

/-!
Digit model of the 3-adic intersection. An infinite input is admitted when
both digit streams use only 0 and 1 and multiplication is correct modulo
3^n at every depth n. This file uses neither topology nor a p-adic library.
-/
namespace Cantor.Walk

abbrev Stream := Nat → Nat

def read (u : Stream) : Nat → Nat
  | 0 => 0
  | n+1 => read u n + 3^n * u n

def Allowed (u : Stream) : Prop := ∀ n, u n ≤ 1

def Compatible (M : Nat) (u w : Stream) : Prop :=
  Allowed u ∧ Allowed w ∧ ∀ n, M * read u n % 3^n = read w n

def Admitted (M : Nat) (u : Stream) : Prop := ∃ w, Compatible M u w

variable {M : Nat} {u w : Stream}

theorem read_word (h : Allowed u) (n : Nat) : Word n (read u n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact word_snoc ih (h k)

theorem read_bound (h : Allowed u) (n : Nat) : read u n < 3^n := by
  have t := word_bound (read_word h n)
  omega

theorem read_ext (hu : Allowed u) (hw : Allowed w) {n : Nat} (h : read u n = read w n) :
    ∀ i, i < n → u i = w i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [read,read] at h
    have e := congrArg (· % 3^n) h
    dsimp only at e
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (read_bound hu n), Nat.mod_eq_of_lt (read_bound hw n)] at e
    intro i hi
    by_cases hlt : i < n
    · exact ih e i hlt
    rw [show i = n by omega]
    rw [e] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel h)

theorem admitted_iff_carry :
    Admitted M u ↔ ∃ v : Stream, v 0 = 0 ∧ ∀ i, Carry M (v i) (u i) (v (i+1)) := by
  constructor
  · rintro ⟨w, hu, hw, hmod⟩
    let v := fun n => M * read u n / 3^n
    have h (n : Nat) : M * read u n = read w n + 3^n * v n := by
      rw [← hmod]
      exact (Nat.mod_add_div _ _).symm
    refine ⟨v, by simp [v,read], ?_⟩
    intro i
    refine ⟨hu i, w i, hw i, ?_⟩
    have z := h (i+1)
    rw [read,read,Nat.mul_add,h i,Nat.mul_left_comm M (3^i), Nat.pow_succ,
        Nat.mul_assoc (3^i) 3] at z
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 3^i)
    rw [Nat.mul_add,Nat.mul_add]
    omega
  · rintro ⟨v, start, valid⟩
    have out (i : Nat) : ∃ b, b ≤ 1 ∧ M * u i + v i = b + 3 * v (i+1) :=
      (valid i).2
    let w := fun i => Classical.choose (out i)
    have hw (i : Nat) : w i ≤ 1 ∧ M * u i + v i = w i + 3 * v (i+1) :=
      Classical.choose_spec (out i)
    have allow : Allowed w := fun i => (hw i).1
    have h (n : Nat) : M * read u n = read w n + 3^n * v n := by
      induction n with
      | zero => simp [read,start]
      | succ i ih =>
        rw [read,read,Nat.mul_add,ih,Nat.mul_left_comm M (3^i), Nat.pow_succ,
            Nat.mul_assoc (3^i) 3]
        have e := congrArg (3^i * ·) (hw i).2
        dsimp only at e
        rw [Nat.mul_add, Nat.mul_add] at e
        omega
    refine ⟨w,fun i => (valid i).1,allow,?_⟩
    intro n
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (read_bound allow n)]

/-- Every admissible input is eventually periodic if no reachable carry has
    two returns with different first digits. -/
theorem admitted_periodic (hm : 0 < M)
    (noTwo : ∀ c, Path (Carry M) 0 c → ¬TwoReturns (Carry M) c)
    (hu : Admitted M u) :
    ∃ s p : Nat, 0 < p ∧ PeriodicFrom u s p := by
  obtain ⟨v,h0,hv⟩ := admitted_iff_carry.mp hu
  obtain ⟨s,p,hp,_,he⟩ := carry_periodic (v:=v) (u:=u) hm h0 hv noTwo
  exact ⟨s,p,hp,he⟩

/-- An explicit countability witness, encoding input by start, period
    and the integer value of the prefix up to the end of one period. -/
theorem admitted_countable (hm : 0 < M)
    (noTwo : ∀ c, Path (Carry M) 0 c → ¬TwoReturns (Carry M) c) :
    ∃ code : {a : Stream // Admitted M a} → Nat × Nat × Nat,
      ∀ a b, code a = code b → a = b := by
  let X := {a : Stream // Admitted M a}
  have allowed (a : X) : Allowed a.val := by
    obtain ⟨_,h,_,_⟩ := a.property
    exact h
  have per (a : X) := admitted_periodic hm noTwo a.property
  let s := fun a => Classical.choose (per a)
  have ex (a : X) : ∃ p, 0 < p ∧ PeriodicFrom a.val (s a) p := Classical.choose_spec (per a)
  let p := fun a => Classical.choose (ex a)
  have e (a : X) : 0 < p a ∧ PeriodicFrom a.val (s a) (p a) := Classical.choose_spec (ex a)
  refine ⟨fun a => (s a,p a,read a.val (s a+p a)), ?_⟩
  intro a b eq
  have t := Prod.mk.inj eq
  have hs := t.1
  have hp := (Prod.mk.inj t.2).1
  have hr := (Prod.mk.inj t.2).2
  have h := (e a).2
  rw [hs,hp] at h hr
  exact Subtype.ext (prefix_ext (e b).1 h (e b).2 (read_ext (allowed a) (allowed b) hr))

end Cantor.Walk
