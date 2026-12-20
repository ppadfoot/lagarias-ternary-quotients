import Denominator

/-! Rational packing in the two outer thirds. The first n digits give a
binary address. At 3^n ≥ X^2 the address determines the reduced fraction
of denominator at most X uniquely. -/
namespace Cantor.Packing

/-- An orbit with reduced numerator x and denominator d at most X. -/
structure Point (X d x : Nat) : Prop where
  bound : d ≤ X
  pos : 0 < x
  lt : x < d
  reduced : Nat.gcd x d = 1
  orbit : ∀ j : Nat, OuterThirds d ((3^j * x) % d)

/-- Replace digits 0 and 2 of x/d by binary 0 and 1. -/
def address (d x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * address d x n + if 3*((3^n*x)%d) < d then 0 else 1

variable {X d e x y n : Nat}

theorem address_lt (d x n : Nat) : address d x n < 2 ^ n := by
  induction n with
  | zero => simp [address]
  | succ n ih =>
    rw [address, Nat.pow_succ]
    split <;> omega

private theorem next (p : Point X d x) (j : Nat) :
    (3^(j+1)*x)/d = 3*((3^j*x)/d) + if 3*((3^j*x)%d) < d then 0 else 2 := by
  have hp := Nat.lt_trans p.pos p.lt
  have hdiv : 3*((3^j*x)%d)/d =
      if 3*((3^j*x)%d) < d then 0 else 2 := by
    obtain ⟨hl,hu,ho⟩ := p.orbit j
    split
    · exact Nat.div_eq_of_lt (by omega)
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [← hdiv, Nat.pow_succ', Nat.mul_assoc]
  conv =>
    lhs
    rw [← Nat.mod_add_div (3^j*x) d, Nat.mul_add, Nat.mul_left_comm 3 d,
        Nat.add_mul_div_left _ _ hp, Nat.add_comm]

private theorem prefix_eq (p : Point X d x) (q : Point X e y)
    (h : address d x n = address e y n) :
    (3^n*x)/d = (3^n*y)/e := by
  induction n with
  | zero => simp only [Nat.pow_zero, Nat.one_mul, Nat.div_eq_of_lt p.lt,
                         Nat.div_eq_of_lt q.lt]
  | succ n ih =>
    rw [address, address] at h
    rw [next p, next q]
    by_cases hd : 3*((3^n*x)%d) < d <;> by_cases he : 3*((3^n*y)%e) < e <;>
      simp only [hd, he, if_true, if_false] at h ⊢
    all_goals
      have hh := ih (by omega)
      omega

private theorem below {L : Nat} (hl : d*e ≤ L) (hp : 0 < d) (hq : 0 < e)
    (h : (L*x)/d = (L*y)/e) : x*e ≤ y*d := by
  have h1 := congrArg (fun z => z*e) (Nat.div_add_mod (L*x) d)
  have h2 := congrArg (fun z => z*d) (Nat.div_add_mod (L*y) e)
  dsimp only at h1 h2
  rw [Nat.add_mul, Nat.mul_right_comm d, Nat.mul_assoc L, h] at h1
  rw [Nat.add_mul, Nat.mul_right_comm e, Nat.mul_comm e d, Nat.mul_assoc L] at h2
  have hr := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (L*x) hp) hq
  apply Classical.byContradiction
  intro hn
  have hv := Nat.mul_le_mul_left L (show y*d+1 ≤ x*e by omega)
  rw [Nat.mul_succ] at hv
  omega

private theorem den_dvd (cop : Nat.gcd x d = 1) (he : x*e = y*d) : d ∣ e := by
  have h := Nat.dvd_gcd (show d ∣ x*e by rw [he]; exact Nat.dvd_mul_left d y)
    (Nat.dvd_mul_right d e)
  rwa [Nat.gcd_mul_right, cop, Nat.one_mul] at h

theorem injective (p : Point X d x) (q : Point X e y)
    (hn : X*X ≤ 3^n) (h : address d x n = address e y n) :
    d = e ∧ x = y := by
  have hd := Nat.lt_trans p.pos p.lt
  have he := Nat.lt_trans q.pos q.lt
  have hh := prefix_eq p q h
  have h1 := below (Nat.le_trans (Nat.mul_le_mul p.bound q.bound) hn) hd he hh
  have h2 := below (Nat.le_trans (Nat.mul_le_mul q.bound p.bound) hn) he hd hh.symm
  have eq := Nat.le_antisymm h1 h2
  have de := Nat.le_of_dvd he (den_dvd p.reduced eq)
  have ed := Nat.le_of_dvd hd (den_dvd q.reduced eq.symm)
  have same := Nat.le_antisymm de ed
  rw [same] at eq
  exact ⟨same, Nat.mul_right_cancel he eq⟩



private theorem count_keys {l : List Nat} (u : List Nat) (nd : l.Nodup)
    (contained : ∀ i ∈ l, i ∈ u) : l.length ≤ u.length := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    obtain ⟨an, ln⟩ := List.nodup_cons.mp nd
    have mem := contained a (by simp)
    have h : ∀ i ∈ l, i ∈ u.erase a := by
      intro i hi
      have ne : i ≠ a := by intro e; exact an (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (contained i (by simp [hi]))
    have c := ih (u.erase a) ln h
    rw [List.length_erase_of_mem mem] at c
    have hp : 0 < u.length := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- At most 2^n distinct marked fractions (d,x) when the denominator
bound satisfies X^2 ≤ 3^n. -/
theorem count_points (l : List (Nat × Nat)) (nd : l.Nodup)
    (all : ∀ z ∈ l, Point X z.1 z.2)
    (hn : X*X ≤ 3^n) : l.length ≤ 2^n := by
  let f := fun z : Nat × Nat => address z.1 z.2 n
  have nodup : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb hne heq
    have := injective (all _ ha) (all _ hb) hn heq
    exact hne (Prod.ext this.1 this.2)
  have incl : ∀ i ∈ l.map f, i ∈ List.range (2^n) := by
    intro i hi
    obtain ⟨z,_,e⟩ := List.mem_map.mp hi
    rw [← e]
    exact List.mem_range.mpr (address_lt _ _ _)
  have hh := count_keys _ nodup incl
  simpa only [List.length_map, List.length_range] using hh


/-- The order of three is at least L, stated without a group library. -/
def LongOrder (d L : Nat) := ∀ j, 0 < j → j < L → 3^j % d ≠ 1

private theorem shifted (p : Point X d x) (h3 : d % 3 ≠ 0) (i : Nat) :
    Point X d ((3^i*x)%d) := by
  have cop : Nat.gcd d 3 = 1 := by
    have := Nat.mod_lt d (by decide : 0 < 3)
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases (show d%3 = 1 ∨ d%3 = 2 by omega) with h | h <;> rw [h] <;> decide
  have hh : Nat.gcd d (3^i*x) = 1 := by
    induction i with
    | zero => rw [Nat.pow_zero, Nat.one_mul,Nat.gcd_comm,p.reduced]
    | succ i ih =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      have := Nat.gcd_mul_dvd_mul_gcd d 3 (3^i*x)
      rw [cop, ih] at this
      exact Nat.dvd_one.mp this
  refine ⟨p.bound,(p.orbit i).1,(p.orbit i).2.1,?_,?_⟩
  · rw [← Nat.gcd_rec, hh]
  · intro j
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add]
    exact p.orbit _

private theorem cancel {m b : Nat} (hd : 1 < d) (hb : 0 < b)
    (cop : Nat.gcd d m = 1) (e : m%d = b*m%d) : b%d = 1 := by
  have dv : d ∣ (b-1)*m := by
    refine ⟨b*m/d - m/d,?_⟩
    rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul]
    have := Nat.mod_add_div m d
    have := Nat.mod_add_div (b*m) d
    omega
  have cop' := Nat.dvd_gcd (Nat.dvd_mul_right d (b-1)) dv
  rw [Nat.mul_comm d (b-1), Nat.gcd_mul_left, cop, Nat.mul_one] at cop'
  obtain ⟨j,hj⟩ := cop'
  rw [show b = 1+d*j by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private theorem distinct {L i j : Nat} (p : Point X d x) (h3 : d % 3 ≠ 0)
    (ord : LongOrder d L) (ij : i < j) (jl : j < L)
    (same : 3^i*x%d = 3^j*x%d) : False := by
  have cp := (shifted p h3 i).reduced
  rw [← Nat.gcd_rec] at cp
  have hd := p.pos
  have hl := p.lt
  rw [show 3^j*x = 3^(j-i)*(3^i*x) by rw [← Nat.mul_assoc, ← Nat.pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt ij)]] at same
  exact ord (j-i) (by omega) (by omega) (cancel (by omega) (Nat.pow_pos (by decide)) cp same)


private theorem table {L : Nat} (ds : List Nat) (nd : ds.Nodup)
    (all : ∀ d ∈ ds, d ≤ X ∧ CantorDen d ∧ LongOrder d L) :
    ∃ l : List (Nat × Nat), l.Nodup ∧ l.length = ds.length * L ∧
        ∀ z ∈ l, z.1 ∈ ds ∧ Point X z.1 z.2 := by
  induction ds with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
    obtain ⟨notmem,nodup⟩ := List.nodup_cons.mp nd
    obtain ⟨l,nl,len,hl⟩ := ih nodup (fun z hz => all z (by simp [hz]))
    obtain ⟨bound,⟨_,h3,x,pos,lt,red,hx⟩,ord⟩ := all d (by simp)
    have p : Point X d x := ⟨bound,pos,lt,red,hx⟩
    let row := (List.range L).map (fun i => (d,3^i*x % d))
    have hr : ∀ z ∈ row, z.1 = d ∧ Point X z.1 z.2 := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨rfl, shifted p h3 i⟩
    have nr : row.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj ne h
      have hh := congrArg Prod.snd h
      have il := List.mem_range.mp hi
      have jl := List.mem_range.mp hj
      rcases Nat.lt_or_gt_of_ne ne with a | a
      · exact distinct p h3 ord a jl hh
      · exact distinct p h3 ord a il hh.symm
    refine ⟨row ++ l, ?_, ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨nr,nl,?_⟩
      intro z hz z' hz' e
      subst z'
      have := (hl z hz').1
      rw [(hr z hz).1] at this
      exact notmem this
    · simp [row, len, Nat.succ_mul, Nat.add_comm]
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact ⟨List.mem_cons.mpr (Or.inl (hr z h).1), (hr z h).2⟩
      · exact ⟨List.mem_cons.mpr (Or.inr (hl z h).1), (hl z h).2⟩

/-- Each denominator contributes at least L different orbit points.
This is the numerical packing estimate for a list of denominators. -/
theorem count_denominators {L : Nat} (ds : List Nat) (nd : ds.Nodup)
    (all : ∀ d ∈ ds, d ≤ X ∧ CantorDen d ∧ LongOrder d L)
    (hn : X*X ≤ 3^n) : ds.length * L ≤ 2^n := by
  obtain ⟨l,nl,len,hl⟩ := table ds nd all
  rw [← len]
  exact count_points l nl (fun z hz => (hl z hz).2) hn


private theorem scale {m : Nat} (hm : 100 ≤ m) :
    7*(6*m^4+m) ≤ 11*(4*(m-1)^4) := by
  let a := m-1
  have ha : 99 ≤ a := by unfold a; omega
  have h₁ : 99*a ≤ a^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right a ha
  have h₂ : 99*a^2 ≤ a^3 := by rw [Nat.pow_succ' (n := 2)]; exact Nat.mul_le_mul_right (a^2) ha
  have h₃ : 99*a^3 ≤ a^4 := by rw [Nat.pow_succ' (n := 3)]; exact Nat.mul_le_mul_right (a^3) ha
  have ht : m^4 = a^4+4*a^3+6*a^2+4*a+1 := by
    rw [show m=a+1 by unfold a; omega]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  change _ ≤ 11*(4*a^4)
  omega

private theorem geometric {m : Nat} (hm : 100 ≤ m) :
    2^(6*m^4+m) ≤ 3^(4*(m-1)^4) := by
  have h := Nat.pow_le_pow_left (by decide : 2^11 ≤ 3^7) (6*m^4+m)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h
  have t := Nat.le_trans h (Nat.pow_le_pow_right (by decide : 0 < 3) (scale hm))
  rw [Nat.mul_comm 11, Nat.pow_mul, Nat.mul_comm 11, Nat.pow_mul] at t
  exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge t (Nat.pow_lt_pow_left e (by decide))

/-- The good part of the shell has harmonic weight at most 2^(-m).
The right side is the lower endpoint, with denominators cleared. -/
theorem shell_packing {m : Nat} (hm : 100 ≤ m) (ds : List Nat) (nd : ds.Nodup)
    (all : ∀ d ∈ ds, d ≤ 3^(3*m^4) ∧ CantorDen d ∧ LongOrder d (3^((m-1)^4))) :
    ds.length * 2^m ≤ 3^(3*(m-1)^4) := by
  have hn : 3^(3*m^4)*3^(3*m^4) ≤ 3^(6*m^4) := by
    rw [← Nat.pow_add, show 3*m^4+3*m^4 = 6*m^4 by omega]; exact Nat.le_refl _
  have count := Nat.mul_le_mul_right (2^m) (count_denominators ds nd all hn)
  rw [← Nat.pow_add] at count
  have p := Nat.le_trans count (geometric hm)
  rw [Nat.mul_right_comm, show 4*(m-1)^4=3*(m-1)^4+(m-1)^4 by omega, Nat.pow_add] at p
  exact Nat.le_of_mul_le_mul_right p (Nat.pow_pos (by decide))
end Cantor.Packing
