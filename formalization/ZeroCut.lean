import RealTrace
import MetricPadic

/-!
For real solutions with normalized denominator scale, reading the input
from the high end gives paths going *to* zero. A finite quotient exists
exactly when one of the resulting carries is reachable *from* zero.
-/
namespace Cantor.Delay
open Walk MeasureTheory
variable {M Q : ℕ} {x y : ℝ} {v w : ℕ → ℕ}

theorem RealDigits.shift (hy : RealDigits y) (s : ℕ) :
    RealDigits ((3:ℝ)^s*y) := by
  refine ⟨mul_nonneg (by positivity) hy.1,fun j => ?_⟩
  rw [← mul_assoc, ← pow_add]
  exact hy.2 _

theorem RealDigits.unshift (hy : RealDigits y) (s : ℕ) :
    RealDigits (y/3^s) := by
  induction s with
  | zero => simpa
  | succ s ih =>
    rw [pow_succ,← div_div]
    refine ⟨div_nonneg ih.1 (by norm_num),fun j => ?_⟩
    rw [← mul_div_assoc,Nat.floor_div_ofNat]
    exact dig_div (ih.2 _)

private theorem dig_real {a : ℕ} (h : Dig a) : RealDigits (a:ℝ) := by
  refine ⟨by positivity,fun j => ?_⟩
  rw [show (3:ℝ)^j*a = ↑(3^j*a) by push_cast; rfl, Nat.floor_natCast]
  exact (dig_shift j a).mpr h

private theorem scale_floor (a j : ℕ) :
    trunc81 ((a:ℝ)/3^j) j = 27^j*a := by
  unfold trunc81
  have e : (81:ℝ)^j*((a:ℝ)/3^j) = ↑((27:ℕ)^j*a) := by
    push_cast
    rw [← mul_div_assoc]
    apply (div_eq_iff (by positivity)).mpr
    rw [mul_right_comm _ _ ((3:ℝ)^j), ← mul_pow]
    norm_num
  rw [e,Nat.floor_natCast]

private theorem v_pos (t : Trace Q M v w) (n : ℕ) : 0 < v n := by
  induction n with
  | zero => have := t.lead; omega
  | succ n ih => have := t.delA n; omega

private theorem terminating (s : ℕ) (g : Good M) :
    ∃ a b j : ℕ, M*a = 3^s*b ∧ RealPair (3^s) M ((a:ℝ)/3^j) ((b:ℝ)/3^j) := by
  obtain ⟨_,u,pu,du,db⟩ := g
  let a := 3^s*u
  let b := M*u
  have da : Dig a := (dig_shift _ _).mpr du
  have eq : M*a = 3^s*b := Nat.mul_left_comm M _ _
  obtain ⟨j,l,h⟩ := dig_scale (Nat.mul_pos (Nat.pow_pos (by decide)) pu) da
  let X : ℝ := ((3*a:ℕ):ℝ)/3^j
  let Y : ℝ := ((3*b:ℕ):ℝ)/3^j
  have pair : RealPair (3^s) M X Y := by
    have hx := (dig_real ((dig_shift 1 _).mpr da)).unshift j
    have hy := (dig_real ((dig_shift 1 _).mpr db)).unshift j
    refine ⟨hx,hy,?_,?_,?_⟩
    · apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.mul_le_mul_left 3 l
    · rw [Nat.pow_succ] at h
      apply (div_lt_iff₀ (by positivity)).mpr
      exact_mod_cast (show 3*a < 9*3^j by omega)
    · unfold X Y
      rw [← mul_div_assoc,← mul_div_assoc]
      congr 1
      exact_mod_cast (show M*(3*a) = 3^s*(3*b) by
        rw [Nat.mul_left_comm M,eq]; ac_rfl)
  exact ⟨3*a,3*b,j,by rw [Nat.mul_left_comm M,eq]; ac_rfl,pair⟩

/-- At every scale Q = 3^s, some high-end pair has a zero cut exactly
when M has a finite witness. The pair itself need not terminate. -/
theorem good_iff_zero_cut (hm : 0 < M) (s : ℕ) :
    Good M ↔ ∃ v w, Trace (3^s) M v w ∧ ∃ n, M*v n = 3^s*w n := by
  constructor
  · intro g
    obtain ⟨a,b,j,eq,pair⟩ := terminating s g
    refine ⟨_,_,trace_iff_real.mpr ⟨_,_,pair,rfl,rfl⟩,j,?_⟩
    rw [scale_floor,scale_floor,Nat.mul_left_comm M,eq]; ac_rfl
  · rintro ⟨v,w,t,n,eq⟩
    refine ⟨hm,v n,v_pos t n,t.da n,?_⟩
    rw [eq]
    exact (dig_shift _ _).mpr (t.db _)

theorem good_iff_real_zero_cut (hm : 0 < M) (s : ℕ) :
    Good M ↔ ∃ x y, RealPair (3^s) M x y ∧
      ∃ n, M*trunc81 x n = 3^s*trunc81 y n := by
  rw [good_iff_zero_cut hm s]
  constructor
  · rintro ⟨v,w,t,u⟩
    obtain ⟨x,y,h,rfl,rfl⟩ := trace_iff_real.mp t
    exact ⟨x,y,h,u⟩
  · rintro ⟨x,y,h,e⟩
    exact ⟨_,_,trace_iff_real.mpr ⟨x,y,h,rfl,rfl⟩, e⟩

private theorem pad {k l z : ℕ} (h : Word k z) (le : k ≤ l) : Word l z := by
  have e := word_append h (word_zero (l-k))
  rw [Nat.add_sub_of_le le,Nat.mul_zero,Nat.add_zero] at e
  exact e

noncomputable def trunc3 (x : ℝ) (i : ℕ) := ⌊(3:ℝ)^i*x⌋₊

noncomputable def tail3 (x : ℝ) (i : ℕ) := (3:ℝ)^i*x - trunc3 x i

/-- Absorb the power of three into the output before forming the carry. -/
noncomputable def headCarry (M Q : ℕ) (x y : ℝ) (i : ℕ) :=
  trunc3 ((Q:ℝ)*y) i - M*trunc3 x i

def Zeros (x : ℝ) (i r : ℕ) := trunc3 x (i+r) = 3^r * trunc3 x i

private theorem abs_output {s : ℕ} (h : RealPair (3^s) M x y) :
    RealDigits (((3^s:ℕ):ℝ)*y) := by
  push_cast
  exact h.2.1.shift s

private theorem tail3_bounds (h : RealDigits x) (i : ℕ) :
    0 ≤ tail3 x i ∧ tail3 x i ≤ 1/2 := by
  have b := trunc_bounds (h.shift i) 0
  simp only [trunc81,pow_zero,one_mul] at b
  unfold tail3 trunc3
  constructor <;> linarith

theorem cut_identity {s : ℕ} (h : RealPair (3^s) M x y) (i : ℕ) :
    let Q := 3^s
    let c := headCarry M Q x y i
    M*trunc3 x i + c = trunc3 ((Q:ℝ)*y) i ∧ 2*c ≤ M ∧
    (M:ℝ)*tail3 x i = (c:ℝ) + tail3 ((Q:ℝ)*y) i := by
  let z := (((3^s:ℕ):ℝ)*y)
  let c := headCarry M (3^s) x y i
  have a := tail3_bounds h.1 i
  have b : 0 ≤ tail3 z i ∧ tail3 z i ≤ 1/2 := tail3_bounds (abs_output h) i
  have e : (M:ℝ)*tail3 x i =
      (trunc3 z i : ℝ) - (M:ℝ)*trunc3 x i + tail3 z i := by
    unfold tail3
    have H : (M:ℝ)*x = z := h.2.2.2.2
    rw [mul_sub, mul_left_comm (M:ℝ) ((3:ℝ)^i), H]
    ring
  have lo : M * trunc3 x i ≤ trunc3 z i := by
    by_contra! hh
    have l : (trunc3 z i : ℝ) + 1 ≤ (M:ℝ)*trunc3 x i := by
      exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) a.1]
  have F : (M:ℝ)*tail3 x i = (c:ℝ) + tail3 z i := by
    change _ = (↑(trunc3 z i - M*trunc3 x i):ℝ) + _
    rw [Nat.cast_sub lo,Nat.cast_mul]
    exact e
  refine ⟨Nat.add_sub_of_le lo,?_,F⟩
  have hh : 2*(c:ℝ) ≤ M := by
    linarith [mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg (α:=ℝ) M)]
  exact_mod_cast hh

/-- The gap (1/2,1) is excluded for all scales and every real pair. -/
theorem tail_gap {s : ℕ} (h : RealPair (3^s) M x y) (i : ℕ) :
    (M:ℝ)*tail3 x i ≤ 1/2 ∨ 1 ≤ (M:ℝ)*tail3 x i := by
  have e := (cut_identity h i).2.2
  have b := tail3_bounds (abs_output h) i
  rcases Nat.eq_zero_or_pos (headCarry M (3^s) x y i) with zero|pos
  · rw [zero,Nat.cast_zero,zero_add] at e
    exact .inl (e.le.trans b.2)
  · have c : (1:ℝ) ≤ headCarry M (3^s) x y i := by exact_mod_cast pos
    exact .inr (by linarith)

private theorem next3 {z : ℝ} (h : RealDigits z) (i : ℕ) :
    ∃ b : ℕ, b ≤ 1 ∧ trunc3 z (i+1) = 3*trunc3 z i + b := by
  have del : trunc3 z (i+1) / 3 = trunc3 z i := by
    unfold trunc3
    rw [← Nat.floor_div_ofNat,pow_succ]
    congr 1
    ring
  refine ⟨trunc3 z (i+1)%3,?_,by omega⟩
  obtain ⟨k,d⟩ := (show Dig (trunc3 z (i+1)) from h.2 (i+1))
  cases k with
  | zero => simp [Word] at d; simp [d]
  | succ k => rw [Word] at d; exact d.2

/-- Successive real prefixes follow the ordinary graph *toward* zero. -/
theorem reverse_paths {s : ℕ} (h : RealPair (3^s) M x y) (i : ℕ) :
    let c := headCarry M (3^s) x y
    0 < trunc3 x i ∧ (∃ l, Returns.Path M (c i) 0 l (trunc3 x i)) ∧
    ∃ a, trunc3 x (i+1) = 3*trunc3 x i + a ∧ Carry M (c (i+1)) a (c i) := by
  refine ⟨?_,?_,?_⟩
  · have lo : (1:ℝ) ≤ 3^i*x := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by linarith [h.2.2.1])
    exact (Nat.one_le_floor_iff _).mpr lo
  · obtain ⟨k,hk⟩ := h.1.2 i
    obtain ⟨r,hr⟩ := (abs_output h).2 i
    refine ⟨k+r,pad hk (by omega),_,pad hr (by omega),?_⟩
    rw [Nat.mul_zero,Nat.add_zero]
    exact (cut_identity h i).1
  · obtain ⟨a,ha,ea⟩ := next3 h.1 i
    obtain ⟨b,hb,eb⟩ := next3 (abs_output h) i
    refine ⟨a,ea,ha,b,hb,?_⟩
    have low := (cut_identity h i).1
    have high := (cut_identity h (i+1)).1
    rw [ea,eb,Nat.mul_add,Nat.mul_left_comm M] at high
    omega

private theorem splice {s i : ℕ} (hm : 0 < M) (h : RealPair (3^s) M x y)
    (p : Path (Carry M) 0 (headCarry M (3^s) x y i)) : Good M := by
  obtain ⟨pos,⟨l,q⟩,_⟩ := reverse_paths h i
  obtain ⟨k,u,entry⟩ := path_to_word p
  obtain ⟨hu,z,hz,e⟩ := entry.concat q
  rw [Nat.add_zero,Nat.mul_zero,Nat.add_zero] at e
  have nz := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n:=k)) pos
  refine ⟨hm,_,?_,⟨_,hu⟩,?_⟩
  · omega
  · rw [e]; exact ⟨_,hz⟩

private theorem floor_shift (a j r : ℕ) :
    trunc3 ((a:ℝ)/3^j) (j+r) = 3^r*a := by
  unfold trunc3
  have e : (3:ℝ)^(j+r)*((a:ℝ)/3^j) = ↑((3:ℕ)^r*a) := by
    push_cast
    rw [pow_add,← mul_div_assoc]
    apply (div_eq_iff (by positivity)).mpr
    ring
  rw [e,Nat.floor_natCast]

private theorem zero_to_small {s i r : ℕ} (hm : 0 < M) (hr : M < 2*3^r)
    (h : RealPair (3^s) M x y) (z : Zeros x i r) : tail3 x i < 1 / (M:ℝ) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have rpos : (0:ℝ) < 3^r := by positivity
  have ub := (tail3_bounds h.1 (i+r)).2
  have eq : tail3 x (i+r) = 3^r * tail3 x i := by
    unfold tail3
    rw [show trunc3 x (i+r) = _ from z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  rw [eq] at ub
  have bound : (M:ℝ) < 2*3^r := by exact_mod_cast hr
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 3^r by positivity)
  refine ub.trans_lt ?_
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ hp]
  linarith

private theorem small_to_zero {s i : ℕ} (hm : 0 < M) (h : RealPair (3^s) M x y)
    (small : tail3 x i < 1 / (M:ℝ)) : headCarry M (3^s) x y i = 0 := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have hsmall := (lt_div_iff₀ hp).mp small
  have id := (cut_identity h i).2.2
  have lower := (tail3_bounds (abs_output h) i).1
  by_contra! hne
  have ge : (1:ℝ) ≤ headCarry M (3^s) x y i := by
    exact_mod_cast (show 1 ≤ headCarry M (3^s) x y i by omega)
  linarith

/-- All tests quantify over the same normalized real equation.
The small-tail test only inspects the input. -/
theorem meeting (hm : 0 < M) (s r : ℕ) (hr : M < 2*3^r) :
    (Good M ↔ ∃ x y, RealPair (3^s) M x y ∧
        ∃ i, Path (Carry M) 0 (headCarry M (3^s) x y i)) ∧
    (Good M ↔ ∃ x y, RealPair (3^s) M x y ∧ ∃ i, tail3 x i < 1 / (M:ℝ)) ∧
    (Good M ↔ ∃ x y, RealPair (3^s) M x y ∧ ∃ i, Zeros x i r) := by
  let Z := ∃ x y, RealPair (3^s) M x y ∧ ∃ i, Zeros x i r
  let S := ∃ x y, RealPair (3^s) M x y ∧ ∃ i, tail3 x i < 1 / (M:ℝ)
  let H := ∃ x y, RealPair (3^s) M x y ∧ ∃ i, Path (Carry M) 0 (headCarry M (3^s) x y i)
  have a : Good M → Z := by
    intro g
    obtain ⟨u,w,j,_,pair⟩ := terminating s g
    refine ⟨_,_,pair,j,?_⟩
    unfold Zeros
    rw [floor_shift]
    have e : trunc3 ((u:ℝ)/3^j) j = u := by simpa using floor_shift u j 0
    rw [e]
  have b : Z → S := by
    rintro ⟨x,y,h,i,z⟩
    exact ⟨x,y,h,i,zero_to_small hm hr h z⟩
  have c : S → H := by
    rintro ⟨x,y,h,i,z⟩
    exact ⟨x,y,h,i,by rw [small_to_zero hm h z]; exact .refl _⟩
  have d : H → Good M := by
    rintro ⟨x,y,h,i,p⟩
    exact splice hm h p
  exact ⟨⟨c ∘ b ∘ a,d⟩,⟨b ∘ a,d ∘ c⟩,⟨a,d ∘ c ∘ b⟩⟩

/-- The three tests on ordinary ternary digits, real prefixes and
3-adic integers use the same directed graph. -/
theorem three_tests (hm : 0 < M) (s r : ℕ) (hr : M < 2*3^r) :
    (Good M ↔ ∃ x y, RealPair (3^s) M x y ∧ ∃ i, Zeros x i r) ∧
    (Good M ↔ TwoReturns (Carry M) 0) ∧
    (0 < dimH (padicSet M) ↔ Branches M) := by
  exact ⟨(meeting hm s r hr).2.2,good_iff_two_returns hm,
    (padic_positive_iff_content hm).trans (metric_location hm).2.1⟩

/-- One normalized real pair, an inaccessible reverse orbit, no finite
witness and a positive-dimensional 3-adic intersection. -/
theorem family_three_tests (k : ℕ) :
    let m := 621*81^k - 20
    let q := 27*81^k
    (∀ x y : ℝ, RealPair q m x y ↔
      x = 81/20 ∧ y = 93 + 3/20 - 3/(81:ℝ)^k) ∧
    (∀ x y : ℝ, RealPair q m x y → ∀ i,
      ¬ Path (Carry m) 0 (headCarry m q x y i)) ∧
    ¬ Good m ∧ 0 < dimH (padicSet m) := by
  have pos : 1 ≤ (81:ℕ)^k := Nat.pow_pos (by decide)
  have hp : 0 < 621*81^k - 20 := by omega
  obtain ⟨bad,good,_⟩ := shifted_family k 0
  simp only [pow_zero,one_mul] at bad good
  refine ⟨single_real_solution k,?_,bad,(padic_positive_iff_content hp).mpr
    (content_of_code good)⟩
  have hq : 27*81^k = 3^(3+4*k) := by rw [pow_add,pow_mul]; rfl
  rw [hq]
  exact fun _ _ h _ p => bad (splice hp h p)

end Cantor.Delay
