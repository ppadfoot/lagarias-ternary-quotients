import TwoExponents

/-!
For arbitrary binary polynomials P and Q, with Q nonzero, an integer
polynomial H satisfying P = H Q and P(3) = (3^n + 3^k - 2) Q(3)
must equal G = 1 - t + t^k + t^n. This is impossible for k < n < 2k.
When k = 1, every representation lifts. We use sequences of integers
with bounded support for polynomials and the usual Cauchy product.
-/

namespace CantorTwo

def Stops (f : Seq) (d : Nat) : Prop := ∀ i, d ≤ i → f i = 0

def FiniteSeq (f : Seq) : Prop := ∃ d, Stops f d

def Repr (P Q : Seq) (n k : Nat) : Prop :=
  Binary P ∧ Binary Q ∧ (∃ i, Q i ≠ 0) ∧
  ∃ d, Stops P d ∧ Stops Q d ∧ eval P d = (3^n + 3^k - 2) * eval Q d

def intervalSum (a : Seq) : Nat → Int
  | 0 => a 0
  | l+1 => intervalSum a l + a (l+1)

def mul (H Q : Seq) : Seq :=
  fun i => intervalSum (fun j => H j * Q (i-j)) i

def Universal (P Q : Seq) : Prop := ∃ H, FiniteSeq H ∧ P = mul H Q

def mono (k : Nat) : Seq := fun i => if i = k then 1 else 0

def G (n k : Nat) : Seq :=
  fun i => mono 0 i - mono 1 i + mono k i + mono n i

def output (n k : Nat) (Q : Seq) : Seq :=
  fun i => Q i - shift 1 Q i + shift k Q i + shift n Q i

theorem sum_zero {f : Seq} (l : Nat) (h : ∀ i, i ≤ l → f i = 0) : intervalSum f l = 0 := by
  induction l with
  | zero => exact h 0 (Nat.le_refl _)
  | succ l ih =>
    rw [intervalSum, ih (by intro i hi; exact h i (by omega)), h _ (by omega)]
    decide

theorem sum_single {f : Seq} {i l : Nat} (hi : i ≤ l)
    (h : ∀ j, j ≤ l → j ≠ i → f j = 0) : intervalSum f l = f i := by
  induction l with
  | zero => rw [show i = 0 by omega]; rfl
  | succ l ih =>
    rw [intervalSum]
    by_cases he : i = l+1
    · rw [sum_zero _ (by intro j hj; exact h j (by omega) (by omega)), he, Int.zero_add]
    · rw [ih (by omega) (by intro j hj; exact h j (by omega)),
        h (l+1) (by omega) (by omega), Int.add_zero]

theorem mul_mono (Q : Seq) (k i : Nat) : mul (mono k) Q i = shift k Q i := by
  unfold mul shift
  by_cases hk : k ≤ i
  · rw [if_pos hk, sum_single hk (by intro j _ hj; simp [mono, hj])]
    simp [mono]
  · rw [if_neg hk]
    apply sum_zero
    intro j hj
    simp [mono, show j ≠ k by omega]

theorem mul_linear (a b c d Q : Seq) (i : Nat) :
    mul (fun j => a j - b j + c j + d j) Q i =
    mul a Q i - mul b Q i + mul c Q i + mul d Q i := by
  unfold mul
  generalize i = l at *
  suffices hh : ∀ r, intervalSum (fun j => (a j - b j + c j + d j) * Q (l-j)) r =
      intervalSum (fun j => a j * Q (l-j)) r - intervalSum (fun j => b j * Q (l-j)) r
        + intervalSum (fun j => c j * Q (l-j)) r + intervalSum (fun j => d j * Q (l-j)) r from hh l
  intro r
  induction r with
  | zero => simp [intervalSum, Int.add_mul, Int.sub_mul]
  | succ r ih =>
    simp only [intervalSum]
    rw [ih, Int.add_mul, Int.add_mul, Int.sub_mul]
    omega

theorem mul_G (n k : Nat) (Q : Seq) : mul (G n k) Q = output n k Q := by
  funext i
  unfold G output
  rw [mul_linear, mul_mono, mul_mono, mul_mono, mul_mono]
  simp [shift]

theorem mul_sub (a b Q : Seq) (i : Nat) :
    mul (fun j => a j - b j) Q i = mul a Q i - mul b Q i := by
  unfold mul
  suffices hh : ∀ r, intervalSum (fun j => (a j - b j) * Q (i-j)) r =
      intervalSum (fun j => a j * Q (i-j)) r - intervalSum (fun j => b j * Q (i-j)) r from hh i
  intro r
  induction r with
  | zero => simp [intervalSum, Int.sub_mul]
  | succ r ih =>
    simp only [intervalSum]
    rw [ih, Int.sub_mul]
    omega

/-- If all other terms in column i+j vanish, only R i survives. -/
theorem corner {R Q : Seq} {i j : Nat} (one : Q j = 1)
    (h : ∀ u v, u+v = i+j → u ≠ i → R u = 0 ∨ Q v = 0) :
    mul R Q (i+j) = R i := by
  unfold mul
  rw [sum_single (i := i) (by omega) (by
    intro u hu hne
    rcases h u (i+j-u) (by omega) hne with hx | hx <;> simp [hx])]
  rw [show i+j-i = j by omega, one, Int.mul_one]


theorem shifted_stop {Q : Seq} {d : Nat} (hs : Stops Q d) {l N : Nat} (h : l+d ≤ N) :
    Stops (shift l Q) N := by
  intro i hi
  simp [shift, show l ≤ i by omega, hs (i-l) (by omega)]

def rest (a : Seq) (d i : Nat) : Int := eval (fun j => a (i+j)) d

theorem rest_zero (a : Seq) (d : Nat) : rest a d 0 = eval a d := by
  simp [rest]

theorem rest_step {a : Seq} {d : Nat} (hs : Stops a d) (i : Nat) :
    rest a d i = a i + 3 * rest a d (i+1) := by
  unfold rest
  have hh := eval_stop (fun j => a (i+j)) d
    (by intro j hj; exact hs _ (by omega)) (d+1) (by omega)
  rw [← hh, eval]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def Equation (P Q e : Seq) (n k : Nat) : Prop :=
  e 0 = 0 ∧ ∀ i, 3 * e (i+1) = e i + output n k Q i - P i

theorem carry_exists {P Q : Seq} {n k : Nat} (R : Repr P Q n k) (hk : 0 < k) (hn : k < n) :
    ∃ e, Equation P Q e n k := by
  obtain ⟨_, _, _, d, hp, hq, hv⟩ := R
  let L := n+d
  have hp' : Stops P L := by intro i hi; exact hp i (by unfold L at hi; omega)
  have hq' : Stops Q L := by intro i hi; exact hq i (by unfold L at hi; omega)
  have h1 : Stops (shift 1 Q) L := shifted_stop hq (by unfold L; omega)
  have hk' : Stops (shift k Q) L := shifted_stop hq (by unfold L; omega)
  have hn' : Stops (shift n Q) L := shifted_stop hq (by unfold L; omega)
  refine ⟨fun i => rest P L i - rest Q L i + rest (shift 1 Q) L i -
    rest (shift k Q) L i - rest (shift n Q) L i, ?_, ?_⟩
  · simp only [rest_zero]
    unfold L
    rw [eval_shift_stop Q 1 d hq _ (by omega), eval_shift_stop Q k d hq _ (by omega),
      eval_shift_stop Q n d hq _ (by omega), eval_stop P d hp _ (by omega),
      eval_stop Q d hq (n+d) (by omega), hv, Int.sub_mul, Int.add_mul,
      show (3:Int)^1 = 3 by decide]
    omega
  · intro i
    unfold output
    dsimp only
    have t0 := rest_step hp' i
    have t1 := rest_step hq' i
    have t2 := rest_step h1 i
    have t3 := rest_step hk' i
    have t4 := rest_step hn' i
    omega

theorem shifted_bit {Q : Seq} (hq : Binary Q) (m i : Nat) : Bit (shift m Q i) := by
  unfold shift
  split
  · exact hq _
  · unfold Bit; decide

theorem carry_bit {P Q e : Seq} {n k : Nat} (R : Repr P Q n k)
    (E : Equation P Q e n k) (i : Nat) : Bit (e i) := by
  induction i with
  | zero => rw [E.1]; unfold Bit; decide
  | succ i ih =>
    have a := R.1 i
    have b := R.2.1 i
    have c := shifted_bit R.2.1 1 i
    have d := shifted_bit R.2.1 k i
    have f := shifted_bit R.2.1 n i
    have eq := E.2 i
    unfold output at eq
    unfold Bit at *
    omega


/-- Through any initial run where Q shifted by n vanishes, no carry can start. -/
theorem match_low {P Q e : Seq} {n k s : Nat} (R : Repr P Q n k)
    (E : Equation P Q e n k) (lo : ∀ i, i < s → Q i = 0)
    (i : Nat) (hi : i < n+s) : P i = output n k Q i := by
  have step (j : Nat) (hj : j < n+s) (hz : e j = 0) :
      e (j+1) = 0 ∧ P j = output n k Q j := by
    have h : shift n Q j = 0 := by
      unfold shift
      split
      · exact lo _ (by omega)
      · rfl
    have a := R.1 j
    have b := R.2.1 j
    have c := shifted_bit R.2.1 1 j
    have d := shifted_bit R.2.1 k j
    have eq := E.2 j
    unfold output at eq ⊢
    unfold Bit at a b c d
    omega
  suffices hh : e i = 0 from (step i hi hh).2
  induction i with
  | zero => exact E.1
  | succ i ih => exact (step i (by omega) (ih (by omega))).1

/-- At and above the leading column of the shift by n, all other
contributions vanish. The carry bound forces equality there too. -/
theorem match_high {P Q e : Seq} {n k t : Nat} (R : Repr P Q n k)
    (E : Equation P Q e n k) (hk : 0 < k) (hn : k < n)
    (htop : Q t = 1) (top : ∀ i, t < i → Q i = 0) (i : Nat) (hi : n+t ≤ i) :
    P i = output n k Q i := by
  have hb (j : Nat) (hj : j < n) : shift j Q i = 0 := by
    unfold shift
    split
    · exact top _ (by omega)
    · rfl
  have ho : output n k Q i = shift n Q i := by
    unfold output
    rw [hb 1 (by omega), hb k hn, top i (by omega)]
    omega
  have a := R.1 i
  have f := shifted_bit R.2.1 n i
  have c := carry_bit R E i
  have eq := E.2 i
  unfold Bit at a c f
  by_cases h : i = n+t
  · have hs : shift n Q i = 1 := by
      unfold shift
      rw [if_pos (by omega), show i-n=t by omega]
      exact htop
    omega
  · have hs : shift n Q i = 0 := by
      unfold shift
      rw [if_pos (by omega), top _ (by omega)]
    have prev := E.2 (i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at prev
    have v := R.1 (i-1)
    have w := carry_bit R E (i-1)
    have z := shifted_bit R.2.1 n (i-1)
    have hprev : output n k Q (i-1) = shift n Q (i-1) := by
      have hb' (j : Nat) (hj : j < n) : shift j Q (i-1) = 0 := by
        unfold shift
        split
        · exact top _ (by omega)
        · rfl
      unfold output
      rw [hb' 1 (by omega), hb' k hn, top (i-1) (by omega)]
      omega
    unfold Bit at v w z
    omega

theorem extremes {Q : Seq} (hq : Binary Q) (nz : ∃ i, Q i ≠ 0) (fs : FiniteSeq Q) :
    ∃ s t, Q s = 1 ∧ Q t = 1 ∧ (∀ i, i < s → Q i = 0) ∧ (∀ i, t < i → Q i = 0) := by
  have low (j : Nat) (h : Q j ≠ 0) : ∃ s, Q s = 1 ∧ ∀ i, i < s → Q i = 0 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hl : ∃ i, i < j ∧ Q i ≠ 0
      · obtain ⟨i, hi, hh⟩ := hl
        exact ih i hi hh
      have hb := hq j
      unfold Bit at hb
      exact ⟨j, by omega, fun i hi => Decidable.byContradiction fun he => hl ⟨i, hi, he⟩⟩
  obtain ⟨D, hd⟩ := fs
  have high (l j : Nat) (hl : D ≤ j + l) (h : Q j ≠ 0) :
      ∃ t, Q t = 1 ∧ ∀ i, t < i → Q i = 0 := by
    induction l generalizing j with
    | zero => exact False.elim (h (hd j (by omega)))
    | succ l ih =>
      by_cases hu : ∃ i, j < i ∧ Q i ≠ 0
      · obtain ⟨i, hi, hh⟩ := hu
        exact ih i (by omega) hh
      have hb := hq j
      unfold Bit at hb
      exact ⟨j, by omega, fun i hi => Decidable.byContradiction fun he => hu ⟨i, hi, he⟩⟩
  obtain ⟨j, hj⟩ := nz
  obtain ⟨s, hs, lo⟩ := low j hj
  obtain ⟨t, ht, up⟩ := high D j (by omega) hj
  exact ⟨s, t, hs, ht, lo, up⟩


theorem G_finite {n k : Nat} (hk : 0 < k) (hn : k < n) :
    Stops (G n k) (n+1) := by
  intro i hi
  simp [G, mono, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ k by omega,
    show i ≠ n by omega]

/-- Every polynomial quotient for such a representation is forced. -/
theorem forcing {P Q H : Seq} {n k : Nat} (R : Repr P Q n k) (hk : 0 < k) (hn : k < n)
    (fh : FiniteSeq H) (h : P = mul H Q) : H = G n k := by
  obtain ⟨e, he⟩ := carry_exists R hk hn
  have fq : FiniteSeq Q := by
    obtain ⟨d, _, hq, _⟩ := R.2.2.2
    exact ⟨d, hq⟩
  obtain ⟨s,t,hs,ht,lo,up⟩ := extremes R.2.1 R.2.2.1 fq
  let A := fun j => H j - G n k j
  have hz (i : Nat) : mul A Q i = P i - output n k Q i := by
    unfold A
    rw [mul_sub, mul_G, h]
  have low (i : Nat) (hi : i < n) : A i = 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hc : mul A Q (i+s) = A i := by
        apply corner hs
        intro u v huv hu
        by_cases hui : u < i
        · exact Or.inl (ih u hui (by omega))
        · exact Or.inr (lo v (by omega))
      rw [← hc, hz, match_low R he lo (i+s) (by omega), Int.sub_self]
  obtain ⟨d,hd⟩ := fh
  have high (l i : Nat) (hi : n ≤ i) (hl : d+n+1 ≤ i+l) : A i = 0 := by
    induction l generalizing i with
    | zero =>
      unfold A
      rw [hd i (by omega), G_finite hk hn i (by omega)]
      decide
    | succ l ih =>
      have hc : mul A Q (i+t) = A i := by
        apply corner ht
        intro u v huv hu
        by_cases hui : i < u
        · exact Or.inl (ih u (by omega) (by omega))
        · exact Or.inr (up v (by omega))
      rw [← hc, hz, match_high R he hk hn ht up (i+t) (by omega), Int.sub_self]
  funext i
  have hz' : A i = 0 := by
    by_cases hlt : i < n
    · exact low i hlt
    · exact high (d+n+1) i (by omega) (by omega)
  unfold A at hz'
  omega

/-- At k=1 the two shifts by 1 cancel, so the carry stays zero. -/
theorem first_exponent {P Q : Seq} {n : Nat} (R : Repr P Q n 1) (hn : 1 < n) :
    P = mul (G n 1) Q ∧ Universal P Q := by
  obtain ⟨e,E⟩ := carry_exists R (by decide) hn
  have step (i : Nat) (h : e i = 0) : e (i+1) = 0 ∧ P i = output n 1 Q i := by
    have a := R.1 i
    have b := R.2.1 i
    have c := shifted_bit R.2.1 n i
    have eq := E.2 i
    unfold Bit at a b c
    unfold output at eq ⊢
    omega
  have quiet (i : Nat) : e i = 0 := by
    induction i with
    | zero => exact E.1
    | succ i ih => exact (step i ih).1
  have heq : P = mul (G n 1) Q := by
    rw [mul_G]
    exact funext fun i => (step i (quiet i)).2
  exact ⟨heq, G n 1, ⟨n+1, G_finite (by decide) hn⟩, heq⟩


/-- The window k<n<2k forces a forbidden coefficient at n+1. -/
theorem impossible_normalized {Q : Seq} {n k : Nat} (hq : Binary Q) (h0 : Q 0 = 1)
    (hk : 0 < k) (hn : k < n) (hu : n < 2*k) (ho : Binary (output n k Q)) :
    False := by
  have prefix_one (i : Nat) (hi : i < k) : Q i = 1 := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have aa := ih (by omega)
      have bb := hq (i+1)
      have cc := ho (i+1)
      simp [output, shift, show ¬k ≤ i+1 by omega, show ¬n ≤ i+1 by omega] at cc
      unfold Bit at bb cc
      omega
  have down (i : Nat) (hi : k ≤ i) (hi' : i < n) : Q i ≤ Q (i-1) := by
    have aa := prefix_one (i-k) (by omega)
    have bb := ho i
    simp [output, shift, show 1 ≤ i by omega, hi, show ¬n ≤ i by omega, aa] at bb
    unfold Bit at bb
    omega
  have end_pair : Q (n-1) = 1 ∧ Q n = 0 := by
    have aa := prefix_one (n-k) (by omega)
    have bb := ho n
    simp [output, shift, show 1 ≤ n by omega, show k ≤ n by omega, aa, h0] at bb
    have cc := hq (n-1)
    have dd := hq n
    unfold Bit at bb cc dd
    omega
  have all_one (i : Nat) (hi : i < n) : Q i = 1 := by
    have back (d j : Nat) (hj : j < n) (hd : n ≤ j+d+1) : Q j = 1 := by
      induction d generalizing j with
      | zero => rw [show j = n-1 by omega, end_pair.1]
      | succ d ih =>
        by_cases hlt : j < k
        · exact prefix_one j hlt
        by_cases he : j = n-1
        · rw [he, end_pair.1]
        have ha := ih (j+1) (by omega) (by omega)
        have hb := down (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hb
        have hc := hq j
        unfold Bit at hc
        omega
    exact back n i hi (by omega)
  have f := ho (n+1)
  have g := hq (n+1)
  have h1 := all_one 1 (by omega)
  have h2 := all_one (n+1-k) (by omega)
  simp [output, shift, show k ≤ n+1 by omega, h1, h2, end_pair.2,
    show n+1-n=1 by omega] at f
  unfold Bit at f g
  omega

/-- Neither the denominator nor the numerator is required to have
constant coefficient 1. Common initial zeroes shift out automatically. -/
theorem no_universal {P Q : Seq} {n k : Nat} (R : Repr P Q n k) (hk : 0 < k)
    (hn : k < n) (hu : n < 2*k) : ¬ Universal P Q := by
  rintro ⟨H, hf, he⟩
  have hh := forcing R hk hn hf he
  rw [hh, mul_G] at he
  have fq : FiniteSeq Q := by
    obtain ⟨d, _, hq, _⟩ := R.2.2.2
    exact ⟨d, hq⟩
  obtain ⟨s,t,hs,_,lo,_⟩ := extremes R.2.1 R.2.2.1 fq
  let q := fun i => Q (s+i)
  have hq : Binary q := fun i => R.2.1 (s+i)
  have h0 : q 0 = 1 := hs
  have sh (d i : Nat) : shift d Q (s+i) = shift d q i := by
    unfold shift q
    split
    · split
      · rw [show s + i - d = s + (i-d) by omega]
      · exact lo _ (by omega)
    · rw [if_neg (by omega : ¬ d ≤ i)]
  apply impossible_normalized hq h0 hk hn hu
  intro i
  have hp := R.1 (s+i)
  rw [he] at hp
  unfold output at hp ⊢
  rw [sh, sh, sh] at hp
  exact hp





end CantorTwo
