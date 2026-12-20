import Content
import Polynomial

/-! Concrete checks for the examples in Sections 2, 4, 5 and 6.
All digit lists read from low to high. -/
namespace Cantor.Examples

/-- Each row gives the output digit, next label, next carry and signed slack. -/
def trace34 (d c : Nat) : List Nat → List (Nat × Nat × Nat × Int)
  | [] => []
  | a :: xs =>
    let v := 34*a+c
    let x := d/3+9*a
    let y := v/3
    (v%3,x,y,3*(x:Int)-2*(y:Int)) :: trace34 x y xs

theorem witness34 :
    34*31 = 1054 ∧ Word 4 31 ∧ Word 7 1054 ∧ Good 34 ∧
    trace34 0 0 [1,1,0,1,0,0] =
      [(1,9,11,5),(0,12,15,6),(0,4,5,2),(0,10,13,4),(1,3,4,1),(1,1,1,1)] := by
  have a : Word 4 31 := by simp [Word]
  have b : Word 7 1054 := by simp [Word]
  exact ⟨rfl,a,b,⟨by decide,31,by decide,⟨4,a⟩,⟨7,b⟩⟩,by decide⟩

/-- At carry 24 the two returns start with 0 and 1, but 52 lies in the gap. -/
theorem returns52 :
    Returns.Path 52 0 24 6 337 ∧ Returns.Path 52 24 24 3 12 ∧
    Returns.Path 52 24 24 4 37 ∧ ¬ Good 52 ∧ Walk.PositiveContent 52 := by
  have a : Returns.Path 52 0 24 6 337 := ⟨by simp [Word],28,by simp [Word],rfl⟩
  have b : Returns.Path 52 24 24 3 12 := ⟨by simp [Word],0,word_zero _,rfl⟩
  have c : Returns.Path 52 24 24 4 37 := ⟨by simp [Word],4,by simp [Word],rfl⟩
  refine ⟨a,b,c,gap (k:=3) (by decide) (by decide),?_⟩
  apply (Walk.metric_location (by decide : 0 < 52)).2.1.mpr
  exact ⟨24,Walk.word_to_path a,12%3,37%3,by decide,
    Walk.word_to_return (by decide) b,Walk.word_to_return (by decide) c⟩

theorem returns601 :
    2*3^5 < 601 ∧ 601 < 3^6 ∧ Sporadic 601 ∧
    Returns.Path 601 0 69 10 6817 ∧ Returns.Path 601 69 69 3 3 ∧
    Returns.Path 601 69 69 12 61354 ∧ Walk.PositiveContent 601 :=
  ⟨by decide,by decide,primitive_sporadic 0,
    ⟨by simp [Word],22636,by simp [Word],rfl⟩,
    ⟨by simp [Word],9,by simp [Word],rfl⟩,
    ⟨by simp [Word],204394,by simp [Word],rfl⟩,
    (Walk.separation 0 0).2⟩

/-- The first shifted member is 601, the next is 1803. -/
theorem first_cutoff {X : Nat} (hx : X < 1803) (s k : Nat) :
    3^s*(621*81^k-20) ≤ X ↔ 601 ≤ X ∧ s=0 ∧ k=0 := by
  have b : 0 < 3^s := Nat.pow_pos (by decide)
  constructor
  · intro h
    have low := Nat.le_mul_of_pos_left (621*81^k-20) b
    have e : k = 0 := by
      apply Classical.byContradiction; intro nk
      have := Nat.pow_le_pow_right (by decide : 0 < 81) (show 1 ≤ k by omega)
      omega
    subst k
    change 3^s*601 ≤ X at h
    have z : s = 0 := by
      apply Classical.byContradiction; intro ns
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ s by omega)
      omega
    subst s
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact h

open Cantor289

/-- The coefficients of (1−t²−t³+t⁴+t⁵)(1+t²+t³+t⁵) are exactly
those of 1+t⁷+t⁹+t¹⁰, including every coefficient past degree ten. -/
theorem identity289 :
    let Q : List Int := [1,0,1,1,0,1]
    let P : List Int := [1,0,0,0,0,0,0,1,0,1,1]
    val Q = 280 ∧ val P = 80920 ∧ val P = 289 * val Q ∧
      ∀ i, digit P i = hCoeff Q i := by
  have cons {a : Int} {w : List Int} (b : Bit a) (h : Binary w) : Binary (a :: w) := by
    intro i
    cases i with
    | zero => exact b
    | succ i => exact h i
  have nil : Binary [] := by intro i; simp [digit,Bit]
  refine ⟨by decide,by decide,by decide,universal289 _ _ ?_ ?_ (by decide)⟩
  all_goals
    repeat' refine cons (by unfold Bit; decide) ?_
    exact nil

end Cantor.Examples
