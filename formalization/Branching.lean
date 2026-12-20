import Returns

namespace Cantor.Returns


def cutCount (a b : Nat) : Nat → Nat
 | 0 => 1
 | n+1 => cutCount a b (n-(a-1)) + cutCount a b (n-(b-1))
termination_by n => n
decreasing_by all_goals omega

/-- A family of C return paths, distinct in the first N digits. -/
def Prefixes (M c d N B C : Nat) : Prop :=
  ∃ f : Nat → Nat,
    (∀ i, i < C → ∃ l, N ≤ l ∧ l ≤ N+(if N=0 then 0 else B) ∧ Path M c d l (f i)) ∧
    (∀ i j, i < C → j < C → f i % 3^N = f j % 3^N → i=j)

private theorem cancelHead {a x y z n : Nat} (h : Word a x)
    (e : (x+3^a*y) % 3^n = (x+3^a*z) % 3^n) :
    y % 3^(n-a) = z % 3^(n-a) := by
  by_cases hn : a ≤ n
  · have hx : x < 3^a := by have := word_bound h; omega
    rw [show 3^n = 3^a * 3^(n-a) by rw [← Nat.pow_add, Nat.add_sub_of_le hn]] at e
    have eq := congrArg (· / 3^a) e
    simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3)),
         Nat.div_eq_of_lt hx, Nat.zero_add] at eq
    exact eq
  · simp [show n-a=0 by omega,Nat.mod_one]

private theorem headBit {a x y n : Nat} (ha : 0 < a) (hn : 0 < n) :
    (x+3^a*y) % 3^n % 3 = x%3 := by
  rw [Nat.mod_mod_of_dvd _ (show 3 ∣ 3^n from Nat.pow_dvd_pow 3 (show 1 ≤ n from hn))]
  cases a with
  | zero => omega
  | succ a => rw [Nat.pow_succ', Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem cutTree {M c a b x y : Nat} (ha : 0 < a) (hb : a ≤ b)
    (px : Path M c c a x) (py : Path M c c b y) (sep : x%3 ≠ y%3) (n : Nat) :
    Prefixes M c c n (b-1) (cutCount a b n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cutCount]
      exact ⟨fun _ => 0, fun _ _ => ⟨0, by omega, by omega, rfl,0,rfl,by simp⟩,
          fun _ _ _ _ _ => by omega⟩
    | succ n =>
      rw [cutCount,show n-(a-1)=n+1-a by omega,show n-(b-1)=n+1-b by omega]
      obtain ⟨f,hf,if'⟩ := ih (n+1-a) (by omega)
      obtain ⟨g,hg,ig⟩ := ih (n+1-b) (by omega)
      let s := cutCount a b (n+1-a)
      let t := cutCount a b (n+1-b)
      change Prefixes M c c (n+1) (b-1) (s+t)
      refine ⟨fun i => if i < s then x+3^a*f i else y+3^b*g (i-s), ?_, ?_⟩
      · intro i hi
        by_cases h : i < s
        · simp only [if_pos h]
          obtain ⟨l,hl,hl',p⟩ := hf i h
          simp only [Nat.succ_ne_zero,if_false]
          split at hl' <;> exact ⟨a+l,by omega,by omega,px.concat p⟩
        · simp only [if_neg h]
          obtain ⟨l,hl,hl',p⟩ := hg (i-s) (show i-s<t by omega)
          simp only [Nat.succ_ne_zero,if_false]
          split at hl' <;> exact ⟨b+l,by omega,by omega,py.concat p⟩
      · intro i j hi hj e
        dsimp only at e
        have hb' : 0 < b := by omega
        split at e <;> split at e
        · exact if' _ _ (by assumption) (by assumption) (cancelHead px.1 e)
        · apply False.elim
          apply sep
          have h := congrArg (· % 3) e
          dsimp only at h
          rwa [headBit ha (by omega), headBit hb' (by omega)] at h
        · apply False.elim
          apply sep
          have h := congrArg (· % 3) e.symm
          dsimp only at h
          rwa [headBit ha (by omega), headBit hb' (by omega)] at h
        · have e' := ig (i-s) (j-s) (show i-s<t by omega) (show j-s<t by omega)
                             (cancelHead py.1 e)
          omega

theorem entrance {M c d p x n B C : Nat} (h : Path M d c p x)
    (t : Prefixes M c c n B C) : Prefixes M d c (p+n) B C := by
  obtain ⟨f,hf,inj⟩ := t
  refine ⟨fun i => x+3^p*f i,?_,?_⟩
  · intro i hi
    obtain ⟨l,hl,hl',v⟩ := hf i hi
    refine ⟨p+l, by omega, ?_, h.concat v⟩
    split at hl' <;> split <;> omega
  · intro i j hi hj he
    have h' := cancelHead h.1 he
    rw [Nat.add_sub_cancel_left] at h'
    exact inj _ _ hi hj h'

theorem cutLower {a b : Nat} (ha : 0 < a) (hb : a ≤ b) (n s : Nat)
    (h : b*s ≤ n) : 2^s ≤ cutCount a b n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      cases s with
      | zero => rw [cutCount]; decide
      | succ s => rw [Nat.mul_succ] at h; omega
    | succ n =>
      rw [cutCount,show n-(a-1)=n+1-a by omega,show n-(b-1)=n+1-b by omega]
      cases s with
      | zero =>
        have := ih (n+1-a) (by omega) 0 (by simp)
        omega
      | succ s =>
        rw [Nat.mul_succ] at h
        have := ih (n+1-a) (by omega) s (by omega)
        have := ih (n+1-b) (by omega) s (by omega)
        rw [Nat.pow_succ]
        omega

/-- At every truncation depth, the two distinct loops give an injection
of all branch choices stopped on first reaching that depth. -/
theorem branches {M c p a b : Nat} (h : Returns M c p a b)
    (ha : 0 < a) (hb : a ≤ b) (n : Nat) :
    Prefixes M 0 c (p+n) (b-1) (cutCount a b n) := by
  obtain ⟨⟨_,e⟩,⟨_,hx,px⟩,⟨_,hy,py⟩⟩ := h
  exact entrance e (cutTree ha hb px py (by omega) n)

theorem familyBranches (k n : Nat) :
    let a := 4*k+3
    let b := if k=0 then 12 else 12*k+6
    let p := if k=0 then 10 else 12*k+8
    Prefixes (621*81^k-20) 0 (69*81^k) (p+n) (b-1) (cutCount a b n) ∧
    2^(n/b) ≤ cutCount a b n := by
  dsimp only
  refine ⟨branches (returns k) (by omega) (by split <;> omega) n, ?_⟩
  apply cutLower (by omega) (by split <;> omega)
  exact Nat.mul_div_le _ _

end Cantor.Returns
