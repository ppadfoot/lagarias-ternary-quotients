import Delay
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Ordinary real numbers with ternary digits 0 and 1. The integer window at
every fourth place is both necessary and sufficient for the real equation.
The correspondence holds for arbitrary multipliers and denominators.
-/
namespace Cantor.Delay

/-- Test the integer part and every finite prefix to the right of the radix point. -/
def RealDigits (x : ℝ) : Prop := 0 ≤ x ∧ ∀ j : ℕ, Dig ⌊(3 : ℝ)^j*x⌋₊

noncomputable def trunc81 (x : ℝ) (n : ℕ) := ⌊(81 : ℝ)^n*x⌋₊

def RealPair (Q M : ℕ) (x y : ℝ) : Prop :=
  RealDigits x ∧ RealDigits y ∧ 3 ≤ x ∧ x < 9 ∧ (M : ℝ)*x = (Q : ℝ)*y

private theorem scale_le {x y C : ℝ}
    (h : ∀ n : ℕ, (81 : ℝ)^n*x ≤ (81 : ℝ)^n*y + C) : x ≤ y := by
  by_contra! hne
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/(x-y)) (by norm_num : (1:ℝ) < 81)
  have he := (div_lt_iff₀ (sub_pos.mpr hne)).mp hn
  rw [mul_sub] at he
  linarith [h n]

private theorem trunc_del (x : ℝ) (n : ℕ) :
    trunc81 x (n+1) / 81 = trunc81 x n := by
  unfold trunc81
  rw [← Nat.floor_div_ofNat, pow_succ]
  congr 1
  ring

private theorem trunc_iff (x : ℝ) :
    (∀ n, Dig (trunc81 x n)) ↔ ∀ j : ℕ, Dig ⌊(3 : ℝ)^j*x⌋₊ := by
  constructor
  · intro h j
    have H (k : ℕ) : Dig ((trunc81 x j) / 3^k) := by
      induction k with
      | zero => simpa using h j
      | succ k ih => rw [pow_succ,← Nat.div_div_eq_div_mul]; exact dig_div ih
    have e : (trunc81 x j) / 3^(3*j) = ⌊(3:ℝ)^j * x⌋₊ := by
      unfold trunc81
      rw [← Nat.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      apply (div_eq_iff (by positivity)).mpr
      rw [mul_right_comm, ← pow_add,show j+3*j = 4*j by omega,pow_mul]
      norm_num
    rw [← e]; exact H (3*j)
  · intro h n
    simpa [trunc81, pow_mul, show (3:ℝ)^4 = 81 by norm_num] using h (4*n)

theorem trunc_injective {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : trunc81 x = trunc81 y) : x = y := by
  have cmp (a b : ℝ) (h : 0 ≤ b) (e : trunc81 a = trunc81 b) : a ≤ b := by
    apply scale_le (C:=1)
    intro n
    have up : 81^n*a < (trunc81 a n : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [e] at up
    exact up.le.trans (add_le_add_right (Nat.floor_le (by positivity : 0 ≤ (81:ℝ)^n*b)) _)
  exact le_antisymm (cmp _ _ hy he) (cmp _ _ hx he.symm)

private theorem next_bounds {f : ℕ → ℕ} (dig : ∀ i, Dig (f i))
    (del : ∀ i, f (i+1) / 81 = f i) (n : ℕ) :
    81*(f n : ℝ) ≤ f (n+1) ∧ (f (n+1) : ℝ) ≤ 81*(f n : ℝ) + 40 := by
  have units {a : ℕ} (ha : Dig a) : a%3 ≤ 1 := by
    obtain ⟨k,h⟩ := ha
    cases k with
    | zero => simp [Word] at h; simp [h]
    | succ k => rw [Word] at h; exact h.2
  have d := dig (n+1)
  have := units d
  have := units (dig_div d)
  have := units (dig_div (dig_div d))
  have := units (dig_div (dig_div (dig_div d)))
  have := del n
  exact_mod_cast (show 81*f n ≤ f (n+1) ∧ f (n+1) ≤ 81*f n + 40 by omega)

private theorem realize {f : ℕ → ℕ} (dig : ∀ i, Dig (f i))
    (del : ∀ i, f (i+1) / 81 = f i) :
    ∃ x : ℝ, RealDigits x ∧ trunc81 x = f ∧
      ∀ n : ℕ, (f n : ℝ) ≤ 81^n*x ∧ 81^n*x ≤ (f n : ℝ) + 1/2 := by
  let l := fun n : ℕ => (f n : ℝ) / 81^n
  let u := fun n : ℕ => ((f n : ℝ)+1/2) / 81^n
  have lm : Monotone l := by
    apply monotone_nat_of_le_succ
    intro n
    unfold l
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (81:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(next_bounds dig del n).1]) (by positivity)
  have um : Antitone u := by
    apply antitone_nat_of_succ_le
    intro n
    unfold u
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity),
        mul_comm ((81:ℝ)^n) 81, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(next_bounds dig del n).2]) (by positivity)
  have lu (n : ℕ) : l n ≤ u n := by
    unfold l u
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have cross (i j : ℕ) : l i ≤ u j := by
    rcases le_total i j with ij|ji
    · exact (lm ij).trans (lu _)
    · exact (lu _).trans (um ji)
  let x := sSup (Set.range l)
  have bd (n : ℕ) : (f n : ℝ) ≤ 81^n*x ∧ 81^n*x ≤ (f n : ℝ) + 1/2 := by
    have bounded : BddAbove (Set.range l) := ⟨u 0, by rintro _ ⟨i,rfl⟩; exact cross i 0⟩
    have l' : l n ≤ x := le_csSup bounded (Set.mem_range_self n)
    have u' : x ≤ u n := csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact cross i n)
    rw [mul_comm (81^n) x]
    exact ⟨(div_le_iff₀ (by positivity)).mp l', (le_div_iff₀ (by positivity)).mp u'⟩
  have hx : 0 ≤ x := by simpa using (Nat.cast_nonneg (f 0)).trans (bd 0).1
  have eq : trunc81 x = f := by
    funext n
    exact (Nat.floor_eq_iff (by positivity : 0 ≤ (81:ℝ)^n*x)).mpr
      ⟨(bd n).1,by linarith [(bd n).2]⟩
  exact ⟨x, ⟨hx,(trunc_iff x).mp (by rwa [eq])⟩,eq,bd⟩

/-- A digit expansion has at most half a unit of unread tail. -/
theorem trunc_bounds {x : ℝ} (hx : RealDigits x) (n : ℕ) :
    (trunc81 x n : ℝ) ≤ 81^n*x ∧ 81^n*x ≤ (trunc81 x n : ℝ) + 1/2 := by
  obtain ⟨z,hz,eq,bd⟩ := realize ((trunc_iff x).mpr hx.2) (trunc_del x)
  rw [trunc_injective hz.1 hx.1 eq] at bd
  exact bd n

private theorem eq_of_windows {Q M : ℕ} {x y : ℝ} (hx : RealDigits x)
    (hy : RealDigits y) (win : ∀ n, Window Q M (trunc81 x n) (trunc81 y n)) :
    (M:ℝ)*x = (Q:ℝ)*y := by
  have B (n : ℕ) :
      81^n*((M:ℝ)*x) ≤ 81^n*((Q:ℝ)*y) + (Q+M)/2 ∧
      81^n*((Q:ℝ)*y) ≤ 81^n*((M:ℝ)*x) + (Q+M)/2 := by
    obtain ⟨xa,xb⟩ := trunc_bounds hx n
    obtain ⟨ya,yb⟩ := trunc_bounds hy n
    have low : 2*((M:ℝ)*trunc81 x n) ≤ 2*((Q:ℝ)*trunc81 y n) + Q := by
      exact_mod_cast (win n).1
    have high : 2*((Q:ℝ)*trunc81 y n) ≤ 2*((M:ℝ)*trunc81 x n) + M := by
      exact_mod_cast (win n).2
    have lm := Nat.cast_nonneg (α:=ℝ) M
    have lq := Nat.cast_nonneg (α:=ℝ) Q
    constructor
    · linarith only [low, mul_le_mul_of_nonneg_left xb lm, mul_le_mul_of_nonneg_left ya lq]
    · linarith only [high, mul_le_mul_of_nonneg_left yb lq, mul_le_mul_of_nonneg_left xa lm]
  exact le_antisymm (scale_le (fun n => (B n).1)) (scale_le (fun n => (B n).2))

private theorem trace_of_pair {Q M : ℕ} {x y : ℝ} (h : RealPair Q M x y) :
    Trace Q M (trunc81 x) (trunc81 y) := by
  obtain ⟨hx,hy,h3,h9,he⟩ := h
  have da := (trunc_iff x).mpr hx.2
  have db := (trunc_iff y).mpr hy.2
  refine ⟨?_,da,db,trunc_del x,trunc_del y,?_⟩
  · have lo : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact h3)
    have hi : ⌊x⌋₊ < 3^2 := (Nat.floor_lt hx.1).mpr (by norm_num; exact h9)
    have di : Dig ⌊x⌋₊ := by simpa [trunc81] using da 0
    have small := dig_below di hi
    simp only [trunc81,pow_zero,one_mul]
    omega
  · intro n
    obtain ⟨xa,xb⟩ := trunc_bounds hx n
    obtain ⟨ya,yb⟩ := trunc_bounds hy n
    have lm := Nat.cast_nonneg (α:=ℝ) M
    have lq := Nat.cast_nonneg (α:=ℝ) Q
    have e := congrArg (fun z : ℝ => 81^n*z) he
    dsimp only at e
    constructor
    · have low : 2*((M:ℝ)*trunc81 x n) ≤ 2*((Q:ℝ)*trunc81 y n) + Q := by
        linarith only [e, mul_le_mul_of_nonneg_left xa lm, mul_le_mul_of_nonneg_left yb lq]
      exact_mod_cast low
    · have high : 2*((Q:ℝ)*trunc81 y n) ≤ 2*((M:ℝ)*trunc81 x n) + M := by
        linarith only [e, mul_le_mul_of_nonneg_left ya lq, mul_le_mul_of_nonneg_left xb lm]
      exact_mod_cast high

/-- No spurious infinite traces. The integer window at every fourth place
is exactly the normalized real relation, for any coefficients Q and M. -/
theorem trace_iff_real {Q M : ℕ} {v w : ℕ → ℕ} :
    Trace Q M v w ↔ ∃ x y : ℝ, RealPair Q M x y ∧ trunc81 x = v ∧ trunc81 y = w := by
  constructor
  · intro t
    obtain ⟨x,hx,ex,bd⟩ := realize t.da t.delA
    obtain ⟨y,hy,ey,_⟩ := realize t.db t.delB
    have he := eq_of_windows (Q:=Q) (M:=M) hx hy (by rw [ex,ey]; exact t.win)
    have b : (v 0 : ℝ) ≤ x ∧ x ≤ (v 0 : ℝ) + 1/2 := by simpa using bd 0
    have r : 3 ≤ x ∧ x < 9 := by
      rcases t.lead with h | h <;> rw [h] at b <;> norm_num at b <;> constructor <;> linarith
    exact ⟨x,y,⟨hx,hy,r.1,r.2,he⟩,ex,ey⟩
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact trace_of_pair h

private theorem pair_value {k : ℕ} {x y : ℝ}
    (h : RealPair (27*81^k) (621*81^k-20) x y) :
    x = 81/20 ∧ y = 93 + 3/20 - 3/(81:ℝ)^k := by
  have pos : 1 ≤ (81:ℕ)^k := Nat.pow_pos (by decide)
  have e : 621*81^k-20+20 = 23*(27*81^k) := by omega
  have eq (n : ℕ) : 20 * (trunc81 x n : ℝ) + 1 = 81^n * 81 := by
    have H := rigidity ⟨k,rfl⟩ e (trace_of_pair h) n
    rw [Nat.pow_succ] at H
    exact_mod_cast H
  have ex : x = 81/20 := by
    apply le_antisymm <;> apply scale_le (C:=1) <;> intro n
    · linarith only [eq n, (trunc_bounds h.1 n).2]
    · linarith only [eq n, (trunc_bounds h.1 n).1]
  refine ⟨ex,?_⟩
  have he := h.2.2.2.2
  rw [ex,Nat.cast_sub (show 20 ≤ 621*81^k by omega)] at he
  push_cast at he
  have nonzero : (81:ℝ)^k ≠ 0 := by positivity
  apply mul_left_cancel₀ nonzero
  rw [mul_sub,mul_div_cancel₀ _ nonzero]
  linarith only [he]

/-- Existence and uniqueness in ordinary real digits, including k = 0. -/
theorem single_real_solution (k : ℕ) (x y : ℝ) :
    RealPair (27*81^k) (621*81^k-20) x y ↔
      x = 81/20 ∧ y = 93 + 3/20 - 3/(81:ℝ)^k := by
  refine ⟨pair_value,?_⟩
  have pos : 1 ≤ (81:ℕ)^k := Nat.pow_pos (by decide)
  have e : 621*81^k-20+20 = 23*(27*81^k) := by omega
  obtain ⟨a,b,t,_,_⟩ := trace_iff_real.mp (canonical (k:=k) rfl e)
  obtain ⟨ha,hb⟩ := pair_value t
  rintro ⟨rfl,rfl⟩
  rwa [← ha,← hb]

end Cantor.Delay
