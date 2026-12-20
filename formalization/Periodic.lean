import Std

/-!
Two returns and periodicity. The state and input types are arbitrary.
Finiteness is needed only for states occurring along the given infinite path.
-/
namespace Cantor.Walk

variable {V A : Type}

/-- Finite path, possibly empty. -/
inductive Path (E : V → A → V → Prop) : V → V → Prop where
  | refl (v : V) : Path E v v
  | step {v u w : V} {a : A} : Path E v u → E u a w → Path E v w

def Return (E : V → A → V → Prop) (v : V) (a : A) : Prop :=
  ∃ w, E v a w ∧ Path E w v

def TwoReturns (E : V → A → V → Prop) (v : V) : Prop :=
  ∃ a b, a ≠ b ∧ Return E v a ∧ Return E v b

def Deterministic (E : V → A → V → Prop) : Prop :=
  ∀ {v a w w'}, E v a w → E v a w' → w = w'

def PeriodicFrom (u : Nat → A) (s p : Nat) : Prop :=
  ∀ n, s ≤ n → u (n+p) = u n

private def Recurrent (v : Nat → V) (x : V) : Prop :=
  ∀ t, ∃ i, t ≤ i ∧ v i = x

private theorem recurrent_tail (v : Nat → V) (S : List V) :
    ∃ t, ∀ n, t ≤ n → v n ∈ S → Recurrent v (v n) := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases h : Recurrent v x
    · refine ⟨t, ?_⟩
      intro n hn hm
      rcases List.mem_cons.mp hm with hx | hxs
      · rw [hx]; exact h
      · exact ht n hn hxs
    · obtain ⟨u, hu⟩ := Classical.not_forall.mp h
      refine ⟨max t u, ?_⟩
      intro n hn hm
      rcases List.mem_cons.mp hm with hx | hxs
      · exact False.elim (hu ⟨n, by omega, hx⟩)
      · exact ht n (by omega) hxs

theorem segment {E : V → A → V → Prop} {v : Nat → V} {u : Nat → A}
    (valid : ∀ i, E (v i) (u i) (v (i+1))) {i j : Nat} (h : i ≤ j) :
    Path E (v i) (v j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact .step ih (valid _)

/-- If no reachable state admits returns starting with different labels, then
the states and labels along any infinite path are eventually periodic. -/
theorem periodic_of_no_two_returns {E : V → A → V → Prop}
    (det : Deterministic E) {v : Nat → V} {u : Nat → A}
    (valid : ∀ i, E (v i) (u i) (v (i+1)))
    (S : List V) (finite : ∀ i, v i ∈ S)
    (noTwo : ∀ x, Path E (v 0) x → ¬TwoReturns E x) :
    ∃ s p : Nat, 0 < p ∧ PeriodicFrom v s p ∧ PeriodicFrom u s p := by
  obtain ⟨s, hs⟩ := recurrent_tail v S
  have back (n : Nat) (hn : s ≤ n) : Return E (v n) (u n) := by
    obtain ⟨j, hj, eq⟩ := hs n hn (finite n) (n+1)
    exact ⟨v (n+1), valid n, eq ▸ segment valid hj⟩
  have agree (i j : Nat) (hi : s ≤ i) (hj : s ≤ j) (e : v i = v j) : u i = u j := by
    apply Classical.byContradiction
    intro ne
    exact noTwo (v i) (segment valid (Nat.zero_le i))
      ⟨u i, u j, ne, back i hi, e.symm ▸ back j hj⟩
  obtain ⟨t, ht, eq⟩ := hs s (Nat.le_refl _) (finite s) (s+1)
  have periodic : PeriodicFrom v s (t-s) := by
    intro n hn
    induction hn with
    | refl => rwa [Nat.add_sub_of_le (by omega : s ≤ t)]
    | @step i hi ih =>
      change s ≤ i at hi
      have a := valid (i+(t-s))
      rw [agree _ _ (by omega : s ≤ i+(t-s)) hi ih, ih] at a
      rw [show i.succ + (t-s) = i+(t-s)+1 by omega]
      exact det a (valid i)
  exact ⟨s, t-s, by omega, periodic,
    fun n hn => agree _ _ (by omega : s ≤ n+(t-s)) hn (periodic n hn)⟩

/-- Fixed s,p reduce equality of two eventually periodic inputs to a finite prefix. -/
theorem prefix_ext {u w : Nat → A} {s p : Nat} (hp : 0 < p)
    (hu : PeriodicFrom u s p) (hw : PeriodicFrom w s p)
    (h : ∀ n, n < s+p → u n = w n) : u = w := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < s+p
    · exact h n small
    have e := ih (n-p) (by omega)
    have a := hu (n-p) (by omega)
    have b := hw (n-p) (by omega)
    rw [Nat.sub_add_cancel (by omega : p ≤ n)] at a b
    exact a.trans (e.trans b.symm)

end Cantor.Walk
