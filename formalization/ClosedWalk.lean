import Branch
import CarryGraph
import Denominator

/-!
The finite graph dichotomy for the density comparison. Everything happens
inside a reachable set of retained carries. No choice of a prime, measure
or order estimate is needed for this part.
-/
namespace Cantor.Walk

theorem Path.concatPath {V A : Type} {E : V → A → V → Prop} {x y z : V}
    (p : Path E x y) (r : Path E y z) : Path E x z := by
  induction r with
  | refl => exact p
  | step _ e ih => exact .step ih e

/-- Process the vertices one at a time. If the current chosen vertex
reaches the next candidate, move to it, preserving every earlier return. -/
theorem terminal_vertex {V A : Type} {E : V → A → V → Prop} (x : V)
    (s : List V) :
    ∃ c, Path E x c ∧ ∀ d ∈ s, Path E c d → Path E d c := by
  induction s with
  | nil => exact ⟨x,.refl _,by simp⟩
  | cons y ys ih =>
    obtain ⟨c,p,back⟩ := ih
    by_cases h : Path E c y
    · refine ⟨y,p.concatPath h, ?_⟩
      intro d hd r
      rcases List.mem_cons.mp hd with e | e
      · rw [e]; exact .refl _
      · exact (back d e (h.concatPath r)).concatPath h
    · refine ⟨c,p,?_⟩
      intro d hd r
      rcases List.mem_cons.mp hd with e | e
      · exact False.elim (h (e ▸ r))
      · exact back d e r

private def Kept (M g c a d : Nat) : Prop :=
  Carry M c a d ∧ (2*d+1)%g ≠ 0

variable {M g c d u : Nat}

private theorem forget (p : Path (Kept M g) c d) : Path (Carry M) c d := by
  induction p with
  | refl => exact .refl _
  | step _ e ih => exact .step ih e.1

private theorem stays (hg : 4 < g) (p : Path (Kept M g) 0 d) :
    (2*d+1)%g ≠ 0 := by
  cases p with
  | refl => rw [Nat.mod_eq_of_lt (by omega)]; decide
  | step _ e => exact e.2

private def Single (q n t : Nat) : Prop :=
  ∃ a b, a+b=1 ∧ OddStep q n t a b

private theorem step_or_lost (hm : M%3=1)
    (e : Kept M g c u d)
    (uniq : ∀ a b, Kept M g c a b → u = a) :
    Single (M+1) (2*c+1) (2*d+1) ∨ OneLost (M+1) g (2*c+1) (2*d+1) := by
  obtain ⟨⟨ha,b,hb,h⟩,_⟩ := e
  have v := odd_of_carry (show c+M*u=b+3*d by omega)
  rcases (show u+b=1 ∨ (u=0 ∧ b=0) ∨ (u=1 ∧ b=1) by omega)
    with t | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨u,b,t,v⟩
  · have a : c+M*1=1+3*((c+M)/3) := by omega
    refine Or.inr ⟨2*((c+M)/3)+1, ?_, Or.inl ⟨v,odd_of_carry a⟩⟩
    apply Classical.byContradiction
    intro w
    have := uniq 1 ((c+M)/3) ⟨⟨by decide,1,by decide,by omega⟩, w⟩
    omega
  · have a : c+M*0=0+3*(c/3) := by omega
    refine Or.inr ⟨2*(c/3)+1, ?_, Or.inr ⟨v,odd_of_carry a⟩⟩
    apply Classical.byContradiction
    intro w
    have := uniq 0 (c/3) ⟨⟨by decide,0,by decide,by omega⟩, w⟩
    omega

private theorem single_tail {q : Nat} (hg : g%24 = 13) (hq : g ∣ q)
    (f : Nat → Nat)
    (e : ∀ i, Single q (f i) (f (i+1)) ∨ OneLost q g (f i) (f (i+1))) :
    ∃ j, ∀ i, Single q (f (j+i)) (f (j+(i+1))) := by
  by_cases h : ∀ i, Single q (f i) (f (i+1))
  · exact ⟨0,fun i => by simpa using h i⟩
  obtain ⟨j,bad⟩ := Classical.not_forall.mp h
  have lost := (e j).resolve_left bad
  refine ⟨j+1, ?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [← Nat.add_assoc]
    rcases e (j+1+i) with s | v
    · exact s
    · exact False.elim (no_consecutive_lost (k:=i) hg hq
        (fun r => f (j+1+r)) lost ih ⟨_,v⟩)



private theorem single_eq {q n t : Nat} (h : Single q n t) :
    3*t = n ∨ 3*t = n+2*q := by
  obtain ⟨a,b,ab,e⟩ := h
  unfold OddStep at e
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one] at e <;> omega

/-- The arithmetic obstruction at two consecutive forks turns a retained
walk without two returns into a walk with only single exits. Its odd
coordinates are the numerators of the forced ternary orbit. -/
theorem branch_or_forced (hm : M%3 = 1) (hg : g%24 = 13) (hq : g ∣ M+1) :
    (∃ c, Path (Carry M) 0 c ∧ TwoReturns (Carry M) c) ∨
    (∃ f : Nat → Nat, (∀ i, 0 < f i ∧ f i < M+1 ∧ f i % g ≠ 0) ∧
      (∀ i, 3*f (i+1) = f i ∨ 3*f (i+1) = f i + 2*(M+1))) := by
  classical
  by_cases returns : ∃ c, Path (Carry M) 0 c ∧ TwoReturns (Carry M) c
  · exact Or.inl returns
  right
  have pm : 0 < M := by omega
  have pg : 4 < g := by omega
  obtain ⟨s, start, back⟩ := terminal_vertex (E := Kept M g) 0 (List.range M)
  have toS {c : Nat} (p : Path (Kept M g) s c) : Path (Kept M g) c s := by
    have := carry_bound pm (forget (start.concatPath p))
    exact back _ (List.mem_range.mpr (by omega)) p
  let V := {c : Nat // Path (Kept M g) s c}
  have walk (x : V) : ∃ y : V, ∃ u, Kept M g x.val u y.val := by
    have p := start.concatPath x.property
    obtain ⟨a,b,d,ha,hb,e,_,k,_⟩ := Pruned.retained_exit hm pg hq
      (carry_bound pm (forget p)) (stays pg p)
    have edge : Kept M g x.val a d := ⟨⟨ha,b,hb,by omega⟩,k⟩
    exact ⟨⟨d,.step x.property edge⟩,a,edge⟩
  let v : Nat → V := Nat.rec (motive := fun _ => V)
    ⟨s,Path.refl s⟩ (fun _ x => Classical.choose (walk x))
  let f : Nat → Nat := fun i => 2*(v i).val+1
  have valid (i : Nat) : 0 < f i ∧ f i < M+1 ∧ f i % g ≠ 0 := by
    have p := start.concatPath (v i).property
    have := carry_bound pm (forget p)
    exact ⟨by unfold f; omega, by unfold f; omega, stays pg p⟩
  have step (i : Nat) :
      Single (M+1) (f i) (f (i+1)) ∨ OneLost (M+1) g (f i) (f (i+1)) := by
    obtain ⟨a,e⟩ : ∃ a, Kept M g (v i).val a (v (i+1)).val :=
      Classical.choose_spec (walk (v i))
    apply step_or_lost hm e
    intro u b e'
    apply Classical.byContradiction
    intro ne
    have r := (v i).property
    have ret {w a : Nat} (t : Kept M g (v i).val a w) :
        Return (Carry M) (v i).val a :=
      ⟨w,t.1,forget ((toS (.step r t)).concatPath r)⟩
    exact returns ⟨(v i).val,forget (start.concatPath r),a,u,ne,ret e,ret e'⟩
  obtain ⟨j,h⟩ := single_tail hg hq f step
  exact ⟨fun i => f (j+i),fun i => valid (j+i),fun i => single_eq (h i)⟩



/-- A reachable pair of returns, or a denominator in the middle-third
avoidance set. No squarefreeness assumption on g is needed. -/
theorem two_returns_or_denominator (hm : M%3 = 1) (hg : g%24 = 13) (hq : g ∣ M+1) :
    (∃ c, Path (Carry M) 0 c ∧ TwoReturns (Carry M) c) ∨
    ∃ d, CantorDen d ∧ d ∣ M+1 ∧ Nat.gcd d g ≠ 1 := by
  rcases branch_or_forced hm hg hq with h | ⟨f,u,v⟩
  · exact Or.inl h
  · exact Or.inr (forced_denominator (by omega) hq f u v)

/-- It suffices that g have no small nontrivial divisors and that M+1
have no large forced denominators. -/
theorem two_returns_of_sieve {T : Nat} (hm : M%3 = 1) (hg : g%24 = 13)
    (hq : g ∣ M+1) (rough : ∀ a, a ∣ g → 1 < a → T < a)
    (small : ∀ d, CantorDen d → d ∣ M+1 → d ≤ T) :
    ∃ c, Path (Carry M) 0 c ∧ TwoReturns (Carry M) c := by
  rcases two_returns_or_denominator hm hg hq with h | ⟨d,hd,dq,hne⟩
  · exact h
  have hp := Nat.gcd_pos_of_pos_left g (show 0 < d by have := hd.1; omega)
  have := rough (Nat.gcd d g) (Nat.gcd_dvd_right _ _) (by omega)
  have := Nat.le_of_dvd (show 0 < d by have := hd.1; omega) (Nat.gcd_dvd_left d g)
  have := small d hd dq
  omega

end Cantor.Walk
