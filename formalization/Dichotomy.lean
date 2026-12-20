import Coding

/-! A purely discrete dichotomy for compatible ternary input streams.
An admitted set is countable or contains a copy of the binary shift
with exact affine scaling of the first disagreement. -/
namespace Cantor.Walk

def CountableInputs (M : Nat) : Prop :=
  ∃ enc : {u : Stream // Admitted M u} → Nat, ∀ a b, enc a = enc b → a = b

def Branches (M : Nat) : Prop := ∃ c, Path (Carry M) 0 c ∧ TwoReturns (Carry M) c

private def pair (a b : Nat) := (a+b)^2+a

private theorem pair_lt {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d := by
  have t := Nat.mul_le_mul h h
  change (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) at t
  rw [Nat.add_mul _ 1, Nat.mul_add (a+b) (a+b) 1, Nat.mul_one, Nat.one_mul] at t
  unfold pair
  rw [Nat.pow_two,Nat.pow_two]
  omega

private theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have h₁ : ¬ a+b < c+d := fun t => Nat.ne_of_lt (pair_lt t) h
  have h₂ : ¬ c+d < a+b := fun t => Nat.ne_of_lt (pair_lt t) h.symm
  have s : a+b=c+d := by omega
  unfold pair at h
  rw [s] at h
  omega

private theorem no_injection (f : (Nat → Bool) → Nat) (inj : ∀ a b, f a = f b → a = b) :
    False := by
  classical
  let P := fun n => ∃ a : Nat → Bool, f a = n ∧ a n = true
  let t := fun n => if P n then false else true
  by_cases h : P (f t)
  · obtain ⟨a,ha,ea⟩ := h
    have e := inj a t ha
    have et : t (f t) = false := if_pos ⟨a,ha,ea⟩
    rw [e,et] at ea
    contradiction
  · have et : t (f t) = true := if_neg h
    exact h ⟨t,rfl,et⟩

variable {M : Nat}

theorem countable_of_no_branch (hm : 0 < M) (h : ¬ Branches M) : CountableInputs M := by
  obtain ⟨f,hf⟩ := admitted_countable hm (fun c p t => h ⟨c,p,t⟩)
  refine ⟨fun a => pair (f a).1 (pair (f a).2.1 (f a).2.2), ?_⟩
  intro a b e
  have t := pair_inj e
  have s := pair_inj t.2
  exact hf a b (Prod.ext t.1 (Prod.ext s.1 s.2))

theorem uncountable_of_binary (h : BinaryCode M) : ¬ CountableInputs M := by
  obtain ⟨l,k,F,_,ok,dist⟩ := h
  rintro ⟨enc,inj⟩
  apply no_injection (fun b => enc ⟨F b,ok b⟩)
  intro a b he
  have eq : F a = F b := congrArg Subtype.val (inj ⟨F a,ok a⟩ ⟨F b,ok b⟩ he)
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Classical.byContradiction
    intro ne
    exact (dist a b i ih ne).2 (congrArg (fun u => u (l+k*i)) eq)

/-- The three equivalent discrete conditions for a positive multiplier. -/
theorem dichotomy (hm : 0 < M) :
    (Branches M ↔ BinaryCode M) ∧ (BinaryCode M ↔ ¬ CountableInputs M) := by
  have a : Branches M → BinaryCode M := by
    rintro ⟨_,p,t⟩
    exact binary_code p t
  have b : ¬ CountableInputs M → Branches M :=
    fun h => Classical.byContradiction fun ht => h (countable_of_no_branch hm ht)
  exact ⟨⟨a,fun e => b (uncountable_of_binary e)⟩,⟨uncountable_of_binary,fun h => a (b h)⟩⟩

theorem uncountable_of_good (h : Good M) : ¬ CountableInputs M :=
  uncountable_of_binary (binary_code (.refl _) ((good_iff_two_returns h.1).mp h))

theorem family_uncountable (k : Nat) : ¬ CountableInputs (621*81^k-20) :=
  uncountable_of_binary (family_binary_code k)

end Cantor.Walk
