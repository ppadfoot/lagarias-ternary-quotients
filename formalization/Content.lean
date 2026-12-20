import Unified
import Kraft

/-!
A metric formulation using only integers. Agreeing on the first t ternary
digits means having distance at most 3^(-t). The cost is 2^(-r) at depths
l+k*r. All covers are countable, with finite covers padded by empty sets.
-/
namespace Cantor.Walk
variable {M : Nat}

def PositiveContent (M : Nat) : Prop :=
  ∃ l k : Nat, 0 < k ∧ ∀ (U : Nat → Stream → Prop) (r : Nat → Nat),
    (∀ u, Admitted M u → ∃ i, U i u) →
    (∀ i u v, U i u → U i v → ∀ j, j < l+k*r i → u j = v j) →
    ∃ N D : Nat, (∀ i, i < N → r i ≤ D) ∧
      2^D ≤ sumTo (fun i => 2^(D-r i)) N

theorem content_of_code (c : BinaryCode M) : PositiveContent M := by
  obtain ⟨l,k,hk,H⟩ := code_cover c
  refine ⟨l,k,hk,?_⟩
  intro U r cover agree
  apply H U r cover
  intro i u v hu hv j hj
  exact agree i u v hu hv _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj hk) _)

private theorem geometric (N D : Nat) (h : N ≤ D) :
    sumTo (fun i => 2^(D-(i+1))) N + 2^(D-N) = 2^D := by
  induction N with
  | zero => simp [sumTo]
  | succ n ih =>
    have prev := ih (by omega)
    rw [show D-n = D-(n+1)+1 by omega, Nat.pow_succ] at prev
    rw [sumTo]
    omega

/-- Singletons at successively smaller scales refute content for a countable set. -/
theorem uncountable_of_content (h : PositiveContent M) : ¬ CountableInputs M := by
  rintro ⟨enc,inj⟩
  obtain ⟨l,k,hk,H⟩ := h
  let U := fun (i : Nat) (u : Stream) => ∃ a : Admitted M u, enc ⟨u,a⟩ = i
  have cov : ∀ u, Admitted M u → ∃ i, U i u := fun u a => ⟨_,a,rfl⟩
  have same (i : Nat) (u v : Stream) (hu : U i u) (hv : U i v) : u = v := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact congrArg Subtype.val (inj ⟨u,a⟩ ⟨v,b⟩ (ha.trans hb.symm))
  obtain ⟨N,D,bound,weight⟩ := H U (fun i => i+1) cov
    (fun i u v hu hv j _ => congrFun (same i u v hu hv) j)
  have le : N ≤ D := by
    cases N with
    | zero => omega
    | succ n => exact bound n (by omega)
  have p := geometric N D le
  have hp : 0 < 2^(D-N) := Nat.pow_pos (by decide)
  omega

theorem metric_location (hm : 0 < M) :
    (Good M ↔ TwoReturns (Carry M) 0) ∧
    (PositiveContent M ↔ Branches M) ∧
    (PositiveContent M ↔ ¬ CountableInputs M) := by
  obtain ⟨a,b⟩ := dichotomy hm
  have e : PositiveContent M ↔ ¬ CountableInputs M :=
    ⟨uncountable_of_content,fun u => content_of_code (b.mpr u)⟩
  exact ⟨good_iff_two_returns hm,e.trans (a.trans b).symm,e⟩

theorem good_has_content (h : Good M) : PositiveContent M :=
  (metric_location h.1).2.2.mpr (uncountable_of_good h)

theorem coincidence {k : Nat} (l : 3^k ≤ M) (r : 2*M < 3*3^k) :
    (Good M ↔ PositiveContent M) ∧ (PositiveContent M ↔ Low M) := by
  have hm := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) l
  have e : PositiveContent M ↔ Low M :=
    ⟨fun h => low_of_code hm ((dichotomy hm).2.mpr (uncountable_of_content h)),
      fun d => good_has_content ((band l r).mpr d)⟩
  exact ⟨(band l r).trans e.symm,e⟩

theorem separation (k s : Nat) :
    let m := 3^s * (621*81^k-20)
    ¬ Good m ∧ PositiveContent m := by
  obtain ⟨a,b,_⟩ := shifted_family k s
  exact ⟨a,content_of_code b⟩

end Cantor.Walk
