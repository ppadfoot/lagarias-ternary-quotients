import Digits
import Cone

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
