import Std

/-!
For finite 0/1 words, evaluation at 3 with quotient 289 forces
the coefficient identity P = (1 - t² - t³ + t⁴ + t⁵) Q.
The convention is least significant digit first.
-/

namespace Cantor289

def Bit (z : Int) : Prop := 0 ≤ z ∧ z ≤ 1

/-- Value of the finite word at 3. -/
def val : List Int → Int
  | [] => 0
  | a :: xs => a + 3 * val xs

def digit (w : List Int) (i : Nat) : Int := w[i]?.getD 0

def Binary (w : List Int) : Prop := ∀ i, Bit (digit w i)

def tailVal (w : List Int) (i : Nat) : Int := val (w.drop i)

theorem tail_step (w : List Int) (i : Nat) :
    tailVal w i = digit w i + 3 * tailVal w (i + 1) := by
  induction i generalizing w with
  | zero => cases w <;> simp [tailVal, digit, val]
  | succ i ih =>
    cases w with
    | nil => simp [tailVal, digit, val]
    | cons a xs => simpa [tailVal, digit] using ih xs

theorem tail_end (w : List Int) (i : Nat) (h : w.length ≤ i) :
    tailVal w i = 0 := by
  simp [tailVal, List.drop_eq_nil_of_le h, val]

def pad (w : List Int) : List Int := 0 :: 0 :: 0 :: 0 :: 0 :: w

theorem binary_cons (w : List Int) (h : Binary w) : Binary (0 :: w) := by
  intro i
  cases i with
  | zero => simp [Bit, digit]
  | succ i => simpa [digit] using h i

theorem binary_pad (w : List Int) (h : Binary w) : Binary (pad w) := by
  unfold pad
  repeat' apply binary_cons
  exact h

/-- The coefficient of (1 - t² - t³ + t⁴ + t⁵) Q at i.
Five low zeroes make the delayed digits available even near the start. -/
def hCoeff (Q : List Int) (i : Nat) : Int :=
  digit Q i - digit (pad Q) (i+3) - digit (pad Q) (i+2)
    + digit (pad Q) (i+1) + digit (pad Q) i

/-- An integral remainder defined from the high digits. -/
def carry (P Q : List Int) (i : Nat) : Int :=
  tailVal P i - tailVal Q i + tailVal (pad Q) (i+3)
    + tailVal (pad Q) (i+2) - tailVal (pad Q) (i+1) - tailVal (pad Q) i

theorem carry_start (P Q : List Int) (h : val P = 289 * val Q) :
    carry P Q 0 = 0 := by
  simp [carry, tailVal, pad, val]
  omega

theorem carry_end (P Q : List Int) (i : Nat) (h : P.length + Q.length + 5 ≤ i) :
    carry P Q i = 0 := by
  have hp := tail_end P i (by omega)
  have hq := tail_end Q i (by omega)
  have he (j : Nat) (hj : i ≤ j) := tail_end (pad Q) j (by simp [pad]; omega)
  unfold carry
  rw [hp, hq, he _ (by omega), he _ (by omega), he _ (by omega), he _ (by omega)]
  decide

theorem carry_step (P Q : List Int) (i : Nat) :
    3 * carry P Q (i+1) = carry P Q i + hCoeff Q i - digit P i := by
  have t0 := tail_step P i
  have t1 := tail_step Q i
  have t2 := tail_step (pad Q) i
  have t3 := tail_step (pad Q) (i+1)
  have t4 := tail_step (pad Q) (i+2)
  have t5 := tail_step (pad Q) (i+3)
  unfold carry hCoeff
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem digit_pad (Q : List Int) (i : Nat) : digit (pad Q) (i+5) = digit Q i := by
  simp [pad, digit]

def Step (q p e : Nat → Int) (i : Nat) : Prop :=
  3 * e (i+1) =
  e i + q i + q (i+1) - q (i+2) - q (i+3) + q (i+5) - p i

def Pulse (e : Nat → Int) (i : Nat) : Prop := e i = 0 ∧ e (i+1) ≠ 0


/-- A nonzero correction following zero forces another within three columns. -/
theorem pulse_again (q p e : Nat → Int) (hq : ∀ i, Bit (q i)) (hp : ∀ i, Bit (p i))
    (h : ∀ i, Step q p e i) (i : Nat) (hs : Pulse e i) :
    Pulse e (i+2) ∨ Pulse e (i+3) := by
  have a0 := hq i
  have a1 := hq (i+1)
  have a2 := hq (i+2)
  have a3 := hq (i+3)
  have a4 := hq (i+4)
  have a5 := hq (i+5)
  have a6 := hq (i+6)
  have a7 := hq (i+7)
  have a8 := hq (i+8)
  have b0 := hp i
  have b1 := hp (i+1)
  have b2 := hp (i+2)
  have b3 := hp (i+3)
  have t0 := h i
  have t1 := h (i+1)
  have t2 := h (i+2)
  have t3 := h (i+3)
  simp only [Bit, Pulse, Step, Nat.add_assoc,Nat.reduceAdd] at *
  have first : (e (i+1) = 1 ∧ q (i+1) = 1 ∧ q (i+2) = 0 ∧ q (i+3) = 0 ∧ q (i+5) = 1)
      ∨ (e (i+1) = -1 ∧ q (i+1) = 0 ∧ q (i+2) = 1 ∧ q (i+3) = 1 ∧ q (i+5) = 0) := by
    omega
  have split : q (i+4) = 0 ∨ q (i+4) = 1 := by omega
  cases first <;> cases split <;> omega


/-- A finite sequence with this propagation property cannot leave zero. -/
theorem quiet (e : Nat → Int) (start : e 0 = 0)
    (N : Nat) (stop : ∀ i, N ≤ i → e i = 0)
    (again : ∀ i, Pulse e i → Pulse e (i+2) ∨ Pulse e (i+3)) :
    ∀ i, e i = 0 := by
  have no_pulse (d i : Nat) (hi : N ≤ i+d) : ¬Pulse e i := by
    induction d generalizing i with
    | zero =>
      intro h
      exact h.2 (stop _ (by omega))
    | succ d ih =>
      intro h
      cases again i h with
      | inl l => exact ih _ (by omega) l
      | inr r => exact ih _ (by omega) r
  intro i
  induction i with
  | zero => exact start
  | succ i ih =>
    exact Decidable.byContradiction fun h => no_pulse N i (by omega) ⟨ih, h⟩

theorem carry_zero (P Q : List Int) (hp : Binary P) (hq : Binary Q)
    (h : val P = 289 * val Q) : ∀ i, carry P Q i = 0 := by
  apply quiet _ (carry_start P Q h) _ (carry_end P Q)
  apply pulse_again (digit (pad Q)) (digit P) _ (binary_pad Q hq) hp
  intro i
  unfold Step
  rw [digit_pad]
  have hs := carry_step P Q i
  unfold hCoeff at hs
  omega

/-- All finite representations of 289 lift coefficient by coefficient.
No positivity, relative primeness or bound on word length is required. -/
theorem universal289 (P Q : List Int) (hp : Binary P) (hq : Binary Q)
    (h : val P = 289 * val Q) : ∀ i, digit P i = hCoeff Q i := by
  intro i
  have hz := carry_zero P Q hp hq h
  have hs := carry_step P Q i
  rw [hz i, hz (i+1)] at hs
  omega



end Cantor289
