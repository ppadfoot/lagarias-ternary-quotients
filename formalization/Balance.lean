import Std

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
