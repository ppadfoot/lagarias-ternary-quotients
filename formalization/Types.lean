import Classification
import Local

/-! Complete two-parameter classification by polynomial divisibility. -/

namespace CantorTwo

def HasUniversal (n k : Nat) : Prop := ∃ P Q, Repr P Q n k ∧ Universal P Q

def HasLocal (n k : Nat) : Prop := ∃ P Q, Repr P Q n k ∧ ¬ Universal P Q

theorem standard_repr {n k : Nat} (hk : 0 < k) (hn : k < n) :
    Repr (num n k) (den n k) n k := by
  obtain ⟨hbq,hbp,h0,_,_,_,hsq,hsp,he⟩ := explicit_pair hk hn
  refine ⟨hbp, hbq, ⟨0, by omega⟩, n + width n k, hsp, ?_, he _ (Nat.le_refl _)⟩
  exact fun i hi => hsq i (by omega)

theorem den_wide {n k : Nat} (hk : 0 < k) (hn : 2*k ≤ n) :
    den n k = repunit k := by
  have hn' : k < n := by omega
  have hw : width n k = k := by
    have hu : (k-1)/(n-k) = 0 := Nat.div_eq_of_lt (by omega)
    simp [width, blocks, hu]
  funext i
  by_cases hi : i < k
  · rw [den_initial hk hn' hi]
    simp [repunit, hi]
  · rw [den_stop hk hn' i (by omega)]
    simp [repunit, hi]

theorem standard_lift {n k : Nat} (hk : 0 < k) (hn : 2*k ≤ n) :
    Universal (num n k) (den n k) := by
  refine ⟨G n k, ⟨n+1, G_finite hk (by omega)⟩, ?_⟩
  rw [mul_G]
  funext i
  unfold num output
  rw [den_wide hk hn]
  omega

theorem universal_iff {n k : Nat} (hk : 0 < k) (hn : k < n) :
    HasUniversal n k ↔ 2*k ≤ n := by
  constructor
  · rintro ⟨P,Q,R,h⟩
    exact Nat.le_of_not_gt (fun he => no_universal R hk hn he h)
  · intro h
    exact ⟨num n k, den n k, standard_repr hk hn, standard_lift hk h⟩

theorem correction_eval (a b c d w u : Seq) (l : Nat) :
    eval (fun i => a i - b i + c i + d i - 3 * w i + u i) l =
    eval a l - eval b l + eval c l + eval d l - 3 * eval w l + eval u l := by
  induction l generalizing a b c d w u with
  | zero => simp [eval]
  | succ l ih =>
    simp only [eval]
    have h := ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i => c (i+1))
      (fun i => d (i+1)) (fun i => w (i+1)) (fun i => u (i+1))
    rw [h]
    omega

/-- Adding a shifted correction (t-3)W preserves the value at 3. -/
theorem corrected_repr {P Q W : Seq} {n k : Nat} (hk : 0 < k) (hn : k < n)
    (hp : Binary P) (hq : Binary Q) (h0 : Q 0 = 1)
    (fq : FiniteSeq Q) (fw : FiniteSeq W)
    (he : P = (fun i => output n k Q i - 3 * W i + shift 1 W i)) :
    Repr P Q n k := by
  obtain ⟨d,hd⟩ := fq
  obtain ⟨r,hr⟩ := fw
  let L := n+d+r+1
  have ha : 1 + d ≤ L := by unfold L; omega
  have hb : k + d ≤ L := by unfold L; omega
  have hc : n + d ≤ L := by unfold L; omega
  have hw : 1 + r ≤ L := by unfold L; omega
  refine ⟨hp, hq, ⟨0, by omega⟩, L, ?_, ?_, ?_⟩
  · intro i hi
    rw [he]
    unfold output
    dsimp only
    rw [hd i (by omega), shifted_stop hd ha i hi, shifted_stop hd hb i hi,
      shifted_stop hd hc i hi, hr i (by omega), shifted_stop hr hw i hi]
    decide
  · exact fun i hi => hd i (by omega)
  · rw [he]
    unfold output
    rw [correction_eval, eval_shift_stop Q 1 d hd L ha, eval_shift_stop Q k d hd L hb,
      eval_shift_stop Q n d hd L hc, eval_shift_stop W 1 r hr L hw,
      eval_stop Q d hd L (by omega), eval_stop W r hr L (by omega),
      Int.sub_mul, Int.add_mul, show (3:Int)^1 = 3 by decide]
    omega

theorem corrected_local {P Q W : Seq} {n k : Nat} (hk : 0 < k) (hn : k < n)
    (hp : Binary P) (hq : Binary Q) (h0 : Q 0 = 1)
    (fq : FiniteSeq Q) (fw : FiniteSeq W) (hne : P ≠ output n k Q)
    (he : P = (fun i => output n k Q i - 3 * W i + shift 1 W i)) :
    HasLocal n k := by
  have R := corrected_repr hk hn hp hq h0 fq fw he
  refine ⟨P,Q,R,?_⟩
  rintro ⟨H,hf,hh⟩
  rw [forcing R hk hn hf hh, mul_G] at hh
  exact hne hh


theorem local_iff {n k : Nat} (hk : 0 < k) (hn : k < n) :
    HasLocal n k ↔ 2 ≤ k := by
  constructor
  · rintro ⟨P,Q,R,h⟩
    by_cases h1 : k = 1
    · subst k
      exact False.elim (h (first_exponent R hn).2)
    · omega
  · intro hk'
    by_cases hlarge : 2*k ≤ n
    · obtain ⟨P,Q,W,hp,hq,h0,fq,fw,hne,he⟩ := local_pair hk' hlarge
      exact corrected_local hk hn hp hq h0 fq fw hne he
    · have R := standard_repr hk hn
      exact ⟨_,_,R,no_universal R hk hn (by omega)⟩

/-- All cases, including all polynomial quotients in the universal case. -/
theorem classification {n k : Nat} (hk : 0 < k) (hn : k < n) :
    (HasUniversal n k ↔ 2*k ≤ n) ∧ (HasLocal n k ↔ 2 ≤ k) ∧
    ∀ P Q H, Repr P Q n k → FiniteSeq H → P = mul H Q → H = G n k := by
  exact ⟨universal_iff hk hn, local_iff hk hn, fun _ _ _ R => forcing R hk hn⟩



end CantorTwo
