import Std

/-!
Explicit ternary witnesses for 3^n + 3^k - 2 for arbitrary n > k > 0.
The support of Q is the equality set of two integer quotients. The
complementary intervals [jk, jn) propagate by the shifts k and n.
-/

namespace CantorTwo

abbrev Seq := Nat → Int

def Bit (z : Int) : Prop := 0 ≤ z ∧ z ≤ 1

def Binary (a : Seq) : Prop := ∀ i, Bit (a i)

def shift (k : Nat) (a : Seq) : Seq := fun i => if k ≤ i then a (i-k) else 0

def repunit (k : Nat) : Seq := fun i => if i < k then 1 else 0

def den (n k : Nat) : Seq := fun i => if i / k ≤ i / n then 1 else 0

def num (n k : Nat) : Seq := fun i =>
  shift k (den n k) i + shift n (den n k) i - 2 * den n k i
    + 3 * repunit k i - shift 1 (repunit k) i

def gap (n k i : Nat) : Prop := ∃ j : Nat, 0 < j ∧ j*k ≤ i ∧ i < j*n

theorem den_zero {n k : Nat} (hk : 0 < k) (hn : k < n) (i : Nat) :
    den n k i = 0 ↔ gap n k i := by
  have hn0 : 0 < n := by omega
  unfold den gap
  split
  next h =>
    constructor
    · intro h'; contradiction
    · rintro ⟨j, _, hj, hj'⟩
      have u := (Nat.le_div_iff_mul_le hk).mpr hj
      have v : j ≤ i / n := by omega
      have w := (Nat.le_div_iff_mul_le hn0).mp v
      omega
  next h =>
    constructor
    · intro _
      refine ⟨i/k, Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge h), Nat.div_mul_le_self _ _, ?_⟩
      have h' : ¬ i / k * n ≤ i := fun t => h ((Nat.le_div_iff_mul_le hn0).mpr t)
      omega
    · intro _; rfl

theorem gap_step {n k i : Nat} (hn : k < n) (hi : n ≤ i) :
    gap n k i ↔ gap n k (i-k) ∨ gap n k (i-n) := by
  constructor
  · rintro ⟨j, _, lo, up⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_mul] at lo up
      cases j with
      | zero => simp at up; omega
      | succ r =>
        have hg := Nat.mul_le_mul_left r (Nat.le_of_lt hn)
        by_cases hu : i-k < r.succ * n
        · exact Or.inl ⟨r+1, by omega, by omega, hu⟩
        · right
          refine ⟨r+1, by omega, ?_, by omega⟩
          rw [Nat.succ_mul] at hu ⊢
          omega
  · intro h
    rcases h with ⟨j, _, lo, up⟩ | ⟨j, _, lo, up⟩
    all_goals
      refine ⟨j.succ, by omega, ?_, ?_⟩ <;> rw [Nat.succ_mul] <;> omega

theorem den_initial {n k i : Nat} (hk : 0 < k) (hn : k < n) (hi : i < k) :
    den n k i = 1 := by
  have h : ¬ gap n k i := by
    rintro ⟨j, hj, hj', _⟩
    have := Nat.mul_le_mul_right k (show 1 ≤ j from hj)
    rw [Nat.one_mul] at this
    omega
  have h' := mt (den_zero hk hn i).mp h
  unfold den at *
  split <;> simp_all

theorem den_middle {n k i : Nat} (hk : 0 < k) (hn : k < n) (hi : k ≤ i) (hi' : i < n) :
    den n k i = 0 := by
  apply (den_zero hk hn i).mpr
  exact ⟨1, by decide, by simpa, by simpa⟩

theorem den_binary (n k : Nat) : Binary (den n k) := by
  intro i
  unfold den Bit
  split <;> omega

theorem den_and {n k i : Nat} (hk : 0 < k) (hn : k < n) (hi : k ≤ i) :
    den n k i = 0 ↔ shift k (den n k) i = 0 ∨ shift n (den n k) i = 0 := by
  by_cases hn' : n ≤ i
  · simp only [shift, if_pos hi, if_pos hn', den_zero hk hn]
    exact gap_step hn hn'
  · simp [den_middle hk hn hi (by omega), shift, hn']

theorem num_initial {n k : Nat} (hk : 0 < k) (hn : k < n) :
    num n k 0 = 1 := by
  have hn0 : 0 < n := by omega
  have h := den_initial hk hn hk
  simp [num, shift, repunit, h, hk, Nat.ne_of_gt hk, Nat.ne_of_gt hn0]

theorem num_binary {n k : Nat} (hk : 0 < k) (hn : k < n) :
    Binary (num n k) := by
  intro i
  by_cases hz : i = 0
  · subst i
    rw [num_initial hk hn]
    unfold Bit; decide
  by_cases hi : i < k
  · have hj : ¬ n ≤ i := by omega
    have hj' : ¬ k ≤ i := by omega
    simp [num, shift, repunit, den_initial hk hn hi, hj, hj', hi,
      show 1 ≤ i by omega, show i - 1 < k by omega, Bit]
  by_cases he : i = k
  · subst i
    have hk0 := den_initial hk hn hk
    have hd := den_middle hk hn (Nat.le_refl k) hn
    simp [num, shift, repunit, hk0, hd, show ¬ n ≤ k by omega,
      show 1 ≤ k by omega, show k-1 < k by omega, Bit]
  have z := den_and hk hn (show k ≤ i by omega)
  have bd (j : Nat) : Bit (shift j (den n k) i) := by
    unfold shift
    split
    · exact den_binary n k _
    · unfold Bit; decide
  have a := bd k
  have b := bd n
  have c := den_binary n k i
  unfold num
  rw [show repunit k i = 0 by simp [repunit, hi],
      show shift 1 (repunit k) i = 0 by
        simp [shift, repunit, show 1 ≤ i by omega, show ¬ i - 1 < k by omega]]
  unfold Bit at a b c ⊢
  omega


/-- The ceiling of k / (n-k), with n > k > 0. -/
def blocks (n k : Nat) := (k-1) / (n-k) + 1

def width (n k : Nat) := blocks n k * k

theorem block_bounds {n k : Nat} (hk : 0 < k) (hn : k < n) :
    (blocks n k - 1) * (n-k) < k ∧ k ≤ blocks n k * (n-k) := by
  have ha := Nat.div_mul_le_self (k-1) (n-k)
  have hb : ¬ blocks n k * (n-k) ≤ k-1 := by
    intro ht
    have := (Nat.le_div_iff_mul_le (show 0 < n-k by omega)).mpr ht
    unfold blocks at this
    omega
  unfold blocks at *
  rw [Nat.add_sub_cancel]
  omega

theorem width_ge {n k : Nat} : k ≤ width n k := by
  unfold width blocks
  rw [Nat.succ_mul]
  omega

theorem den_stop {n k : Nat} (hk : 0 < k) (hn : k < n) (i : Nat)
    (hi : width n k ≤ i) : den n k i = 0 := by
  have hb : blocks n k ≤ i/k := (Nat.le_div_iff_mul_le hk).mpr hi
  have hj : 0 < i / k := Nat.lt_of_lt_of_le (Nat.succ_pos _) hb
  have h := Nat.le_trans (block_bounds hk hn).2 (Nat.mul_le_mul_right (n-k) hb)
  rw [Nat.mul_sub] at h
  have hu : ¬ ((i/k)+1)*k ≤ i := by
    intro hl
    have := (Nat.le_div_iff_mul_le hk).mpr hl
    omega
  rw [Nat.succ_mul] at hu
  apply (den_zero hk hn i).mpr
  exact ⟨i/k, hj, Nat.div_mul_le_self _ _, by omega⟩

theorem den_top {n k : Nat} (hk : 0 < k) (hn : k < n) :
    den n k (width n k - 1) = 1 := by
  have h : ¬gap n k (width n k - 1) := by
    rintro ⟨j, hj, lo, up⟩
    have hl := (block_bounds hk hn).1
    have hpos : 0 < width n k := Nat.lt_of_lt_of_le hk width_ge
    have hj' : j < blocks n k := by
      by_cases hj' : blocks n k ≤ j
      · have : width n k ≤ j*k := Nat.mul_le_mul_right k hj'
        omega
      · omega
    have ha := Nat.mul_le_mul_right n (show j ≤ blocks n k - 1 by omega)
    rw [Nat.mul_sub] at hl
    have heq : width n k = (blocks n k-1)*k+k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ blocks n k by omega)]
      rfl
    omega
  have h' := mt (den_zero hk hn _).mp h
  unfold den at *
  split <;> simp_all

theorem num_stop {n k : Nat} (hk : 0 < k) (hn : k < n) (i : Nat)
    (hi : n + width n k ≤ i) : num n k i = 0 := by
  have hw : k ≤ width n k := width_ge
  have h0 := den_stop hk hn i (by omega)
  have h1 := den_stop hk hn (i-k) (by omega)
  have h2 := den_stop hk hn (i-n) (by omega)
  simp [num, shift, repunit, h0, h1, h2, show 1 ≤ i by omega,
    show k ≤ i by omega, show n ≤ i by omega, show ¬i < k by omega,
    show ¬i-1 < k by omega]

theorem num_top {n k : Nat} (hk : 0 < k) (hn : k < n) :
    num n k (n + width n k - 1) = 1 := by
  have hw : k ≤ width n k := width_ge
  let i := n + width n k - 1
  have h0 := den_stop hk hn i (by unfold i; omega)
  have h1 := den_stop hk hn (i-k) (by unfold i; omega)
  have h2 : den n k (i-n) = 1 := by
    rw [show i - n = width n k - 1 by unfold i; omega]
    exact den_top hk hn
  change num n k i = 1
  simp [num, shift, repunit, h0, h1, h2, show 1 ≤ i by unfold i; omega,
    show k ≤ i by unfold i; omega, show n ≤ i by unfold i; omega,
    show ¬i < k by unfold i; omega, show ¬i-1 < k by unfold i; omega]


/-- Evaluation of the first d coefficients at 3. -/
def eval (a : Seq) : Nat → Int
  | 0 => 0
  | d+1 => a 0 + 3 * eval (fun i => a (i+1)) d

theorem eval_shift (a : Seq) (k d : Nat) :
    eval (shift k a) (k+d) = 3^k * eval a d := by
  induction k with
  | zero =>
    have : shift 0 a = a := by funext i; simp [shift]
    simp [this]
  | succ k ih =>
    have hh : (fun i => shift (k+1) a (i+1)) = shift k a := by
      funext i
      simp [shift]
    have hl : shift (k+1) a 0 = 0 := by simp [shift]
    rw [Nat.succ_add, eval, hl, hh, ih, Int.pow_succ, Int.mul_assoc,
      Int.mul_left_comm 3, Int.zero_add]

theorem eval_stop (a : Seq) (d : Nat) (hs : ∀ i, d ≤ i → a i = 0)
    (l : Nat) (hl : d ≤ l) : eval a l = eval a d := by
  induction l generalizing a d with
  | zero => rw [show d = 0 by omega]
  | succ l ih =>
    cases d with
    | zero =>
      rw [eval, eval, hs 0 (by omega), ih _ 0 (by intro i _; exact hs _ (by omega)) (by omega)]
      simp [eval]
    | succ d =>
      rw [eval, eval, ih _ d (by intro i hi; exact hs _ (by omega)) (by omega)]

theorem eval_shift_stop (a : Seq) (k d : Nat) (hs : ∀ i, d ≤ i → a i = 0)
    (l : Nat) (hl : k + d ≤ l) : eval (shift k a) l = 3^k * eval a d := by
  have he := eval_shift a k (l-k)
  rw [Nat.add_sub_of_le (by omega : k ≤ l), eval_stop a d hs (l-k) (by omega)] at he
  exact he

theorem eval_linear (a b c d e : Seq) (l : Nat) :
  eval (fun i => a i + b i - 2 * c i + 3 * d i - e i) l =
    eval a l + eval b l - 2 * eval c l + 3 * eval d l - eval e l := by
  induction l generalizing a b c d e with
  | zero => simp [eval]
  | succ l ih =>
    simp only [eval]
    have h := ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i => c (i+1))
      (fun i => d (i+1)) (fun i => e (i+1))
    rw [h]
    omega

theorem witness {n k : Nat} (hk : 0 < k) (hn : k < n) :
    eval (num n k) (n + width n k) =
    (3^n + 3^k - 2) * eval (den n k) (width n k) := by
  have hrs (i : Nat) (hi : k ≤ i) : repunit k i = 0 := by
    simp [repunit, show ¬ i < k by omega]
  have hw : k ≤ width n k := width_ge
  unfold num
  rw [eval_linear, eval_shift_stop _ k _ (den_stop hk hn) _ (by omega),
    eval_shift_stop _ n _ (den_stop hk hn) _ (by omega),
    eval_shift_stop _ 1 _ hrs _ (by omega),
    eval_stop _ _ (den_stop hk hn) (n + width n k) (by omega),
    eval_stop _ _ hrs (n + width n k) (by omega),
    Int.sub_mul, Int.add_mul, show (3:Int)^1 = 3 by decide]
  omega

/-- Exact length for the diagonal n = k + 1. -/
theorem consecutive {k : Nat} (hk : 0 < k) : width (k+1) k = k*k := by
  simp [width, blocks, show k+1-k=1 by omega, Nat.sub_add_cancel hk]

/-- The selected denominator and numerator are finite binary expansions
of the claimed lengths, low digit one, and their base-three values obey
the exact multiplication identity at every sufficient padding length. -/
theorem explicit_pair {n k : Nat} (hk : 0 < k) (hn : k < n) :
    Binary (den n k) ∧ Binary (num n k) ∧
    den n k 0 = 1 ∧ num n k 0 = 1 ∧
    den n k (width n k - 1) = 1 ∧ num n k (n + width n k - 1) = 1 ∧
    (∀ i, width n k ≤ i → den n k i = 0) ∧
    (∀ i, n + width n k ≤ i → num n k i = 0) ∧
    (∀ d, n + width n k ≤ d →
      eval (num n k) d = (3^n + 3^k - 2) * eval (den n k) d) := by
  refine ⟨den_binary n k, num_binary hk hn, den_initial hk hn hk, num_initial hk hn,
    den_top hk hn, num_top hk hn, den_stop hk hn, num_stop hk hn, ?_⟩
  intro d hd
  rw [eval_stop _ _ (num_stop hk hn) d hd,
    eval_stop _ _ (den_stop hk hn) d (by omega)]
  exact witness hk hn




end CantorTwo
