import Main
import Primitive
import Dichotomy
import ClosedWalk

/-!
Comparison in terms of actual digit streams.  The first interval has
no difference between a finite witness and a binary code.  In the
second interval the forced family has a code but no finite witness.
-/
namespace Cantor.Walk
variable {M : Nat} {u : Stream}

/-- A factor three on the multiplier just shifts the output stream. -/
theorem admitted_three : Admitted (3*M) u ↔ Admitted M u := by
  rw [admitted_iff_carry, admitted_iff_carry]
  constructor
  · rintro ⟨v,h0,e⟩
    refine ⟨fun i => v i / 3, by simp [h0], ?_⟩
    intro i
    obtain ⟨a,b,hb,h⟩ := e i
    obtain ⟨_,b',hb',h'⟩ := e (i+1)
    rw [Nat.mul_assoc] at h h'
    refine ⟨a,b',hb',?_⟩
    dsimp only
    omega
  · rintro ⟨v,h0,e⟩
    let w : Stream := fun i => Nat.casesOn i 0 (fun j => M*u j + v j)
    refine ⟨w,rfl,?_⟩
    intro i
    refine ⟨(e i).1,?_⟩
    cases i with
    | zero =>
      refine ⟨0,by decide,?_⟩
      change 3*M*u 0 + 0 = 0+3*(M*u 0 + v 0)
      rw [h0, Nat.mul_assoc]; omega
    | succ i =>
      obtain ⟨_,b,hb,h⟩ := e i
      refine ⟨b,hb,?_⟩
      change 3*M*u (i+1) + (M*u i + v i) = b+3*(M*u (i+1)+v (i+1))
      rw [Nat.mul_assoc, Nat.mul_add]; omega

theorem admitted_shift (s : Nat) : Admitted (3^s*M) u ↔ Admitted M u := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.pow_succ',Nat.mul_assoc,admitted_three,ih]

theorem code_shift (s : Nat) : BinaryCode (3^s*M) ↔ BinaryCode M := by
  simp only [BinaryCode,admitted_shift]

/-- Failure of the lowest-digit test leaves just the zero input. -/
theorem trivial_of_not_low (hm : 0 < M) (h : ¬ Low M) (a : Admitted M u) :
    ∀ i, u i = 0 := by
  induction M using Nat.strongRecOn with
  | ind m ih =>
    by_cases hz : m%3 = 0
    · have eq : m = 3*(m/3) := by omega
      rw [eq,admitted_three] at a
      rw [eq,low_three] at h
      exact ih _ (by omega) (by omega) h a
    have r : m%3 = 2 := by
      have := mt (low_unit hz).mpr h
      omega
    obtain ⟨v,h0,e⟩ := admitted_iff_carry.mp a
    have stop (i : Nat) (hv : v i = 0) : u i = 0 ∧ v (i+1) = 0 := by
      obtain ⟨a',b,hb,h'⟩ := e i
      rcases Nat.eq_zero_or_pos (u i) with z|p
      · rw [z,Nat.mul_zero] at h'
        omega
      · rw [show u i = 1 by omega,Nat.mul_one] at h'
        omega
    have hv (i : Nat) : v i = 0 := by
      induction i with
      | zero => exact h0
      | succ i hi => exact (stop i hi).2
    exact fun i => (stop i (hv i)).1

theorem low_of_code (hm : 0 < M) (code : BinaryCode M) : Low M := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨l,k,F,_,ok,dist⟩ := code
  have ne := (dist (fun _ => false) (fun _ => true) 0 (by intros; omega) (by decide)).2
  exact ne ((trivial_of_not_low hm bad (ok _) _).trans
    (trivial_of_not_low hm bad (ok _) _).symm)

/-- In the first interval the location of branching can always be moved to zero. -/
theorem first_location {k : Nat} (l : 3^k ≤ M) (r : 2*M < 3*3^k) :
    (Low M ↔ Good M) ∧ (Good M ↔ TwoReturns (Carry M) 0) ∧
    (TwoReturns (Carry M) 0 ↔ Branches M) ∧ (Branches M ↔ BinaryCode M) ∧
    (BinaryCode M ↔ ¬ CountableInputs M) := by
  have hm := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) l
  have finite := good_iff_two_returns hm
  have both := dichotomy hm
  refine ⟨(band l r).symm,finite,⟨fun p => ⟨0,.refl _,p⟩,?_⟩,both⟩
  intro b
  exact finite.mp ((band l r).mpr (low_of_code hm (both.1.mp b)))

/-- For all primitive members, one high-end trace, no zero branching,
and two returns at the explicit nonzero carry. -/
theorem three_readings (k : Nat) :
    let m := 621*81^k-20
    let q := 27*81^k
    (∀ v w, Delay.Trace q m v w ↔ v = Delay.input ∧ w = Delay.output k) ∧
    Sporadic m ∧ ¬ TwoReturns (Carry m) 0 ∧
    (Path (Carry m) 0 (69*81^k) ∧ TwoReturns (Carry m) (69*81^k)) ∧
    BinaryCode m ∧ ¬ CountableInputs m := by
  have hp : 0 < 81^k := Nat.pow_pos (by decide)
  have he : 3^(4*k) = 81^k := by rw [Nat.pow_mul]
  have ex := primitive_sporadic k
  rw [he] at ex
  have can := Delay.canonical (k:=k) (Q:=27*81^k) (M:=621*81^k-20) rfl (by omega)
  refine ⟨?_,ex,fun t => ex.2 ((good_iff_two_returns (by omega)).mpr t),
    family_two_returns k,family_binary_code k,family_uncountable k⟩
  intro v w
  constructor
  · intro t
    exact Delay.unique ⟨k,rfl⟩ (by omega) t can
  · rintro ⟨rfl,rfl⟩
    exact can

theorem shifted_family (k s : Nat) :
    let m := 3^s * (621*81^k-20)
    ¬ Good m ∧ BinaryCode m ∧ ¬ CountableInputs m := by
  have a := (three_readings k).2.1.2
  have b := (code_shift s).mpr (family_binary_code k)
  exact ⟨mt (good_shift s _).mp a,b,uncountable_of_binary b⟩

theorem code_of_sieve {g T : Nat} (hm : M%3 = 1) (hg : g%24 = 13)
    (hq : g ∣ M+1) (rough : ∀ a, a ∣ g → 1 < a → T < a)
    (small : ∀ d, CantorDen d → d ∣ M+1 → d ≤ T) :
    BinaryCode M :=
  (dichotomy (M:=M) (by omega)).1.mp (two_returns_of_sieve hm hg hq rough small)
end Cantor.Walk
