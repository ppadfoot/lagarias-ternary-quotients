import Digits

/-!
Integer form of the counting theorem. `count P n` counts 1 through n.
All divisions are on natural numbers. The proof uses no real analysis.
-/
namespace Cantor

open Classical in
noncomputable def hit (P : Nat → Prop) (n : Nat) := if P n then 1 else 0

noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count P n + hit P (n+1)

theorem hit_congr {P R : Nat → Prop} {a b : Nat} (h : P a ↔ R b) :
    hit P a = hit R b := by
  by_cases hp : P a
  · rw [hit, hit, if_pos hp, if_pos (h.mp hp)]
  · rw [hit, hit, if_neg hp, if_neg (mt h.mpr hp)]

theorem count_succ (P : Nat → Prop) (n : Nat) :
    count P (n+1) = count P n + hit P (n+1) := rfl

theorem count_ge {P : Nat → Prop} {a b : Nat} (h : a ≤ b) :
    count P a ≤ count P b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · simp [h']
    · have := ih (by omega)
      rw [count]
      omega

theorem count_le {P R : Nat → Prop} (h : ∀ i, P i → R i) (n : Nat) :
    count P n ≤ count R n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, count]
    apply Nat.add_le_add ih
    unfold hit
    split
    · next hp => simp [h _ hp]
    · exact Nat.zero_le _

theorem count_agree {P R : Nat → Prop} {a b : Nat} (h : a ≤ b)
    (e : ∀ i, a < i → i ≤ b → (P i ↔ R i)) :
    count P b + count R a = count P a + count R b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · rw [h']
    · have t := ih (by omega) (fun i l u => e i l (by omega))
      have c : hit P (b+1) = hit R (b+1) := by
        exact hit_congr (e _ (by omega) (Nat.le_refl _))
      rw [count_succ P b, count_succ R b]
      omega

theorem count_flat {P : Nat → Prop} {a b : Nat} (h : a ≤ b)
    (e : ∀ i, a < i → i ≤ b → ¬P i) :
    count P b = count P a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · rw [h']
    · have t := ih (by omega) (fun i l u => e i l (by omega))
      rw [count, hit, if_neg (e _ (by omega) (Nat.le_refl _)), t, Nat.add_zero]

def ones (n : Nat) : Nat :=
  if n = 0 then 0 else ones (n/3) + if n%3 = 1 then 1 else 0
termination_by n
decreasing_by omega

@[simp] theorem ones_zero : ones 0 = 0 := by rw [ones]; rfl

theorem ones_push (m r : Nat) (hr : r < 3) :
    ones (3*m+r) = ones m + if r = 1 then 1 else 0 := by
  rw [ones]
  split
  · next h => simp [show m = 0 by omega, show r = 0 by omega]
  · rw [show (3*m+r)/3 = m by omega, show (3*m+r)%3 = r by omega]

theorem ones_three (m : Nat) : ones (3*m) = ones m := by
  simpa using ones_push m 0 (by decide)

theorem ones_step (n : Nat) :
    2 * hit Low (n+1) + ones n = 1 + ones (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have cases3 : n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 := by omega
    generalize n/3 = m at cases3
    rcases cases3 with h | h | h <;> subst n
    · rw [ones_three, ones_push m 1 (by decide), hit, if_pos (low_one m), if_pos rfl]
      omega
    · rw [show 3*m+1+1 = 3*m+2 by omega, ones_push m 1 (by decide),
          ones_push m 2 (by decide), hit, if_neg (low_two m), if_pos rfl, if_neg (by decide : ¬ (2:Nat) = 1)]
      omega
    · rw [show 3*m+2+1 = 3*(m+1) by omega, ones_push m 2 (by decide), ones_three]
      rw [hit_congr (P := Low) (R := Low) (low_three (m+1))]
      simpa only [if_neg (by decide : ¬(2:Nat) = 1), Nat.add_zero]
        using ih m (by omega)

theorem count_low (n : Nat) : 2 * count Low n = n + ones n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := ones_step n
    rw [count]
    omega

theorem ones_bound {n k : Nat} (h : n < 3^k) : ones n ≤ k := by
  induction k generalizing n with
  | zero => simp at h; simp [h]
  | succ k ih =>
    rw [Nat.pow_succ'] at h
    have := ih (n := n/3) (by omega)
    rw [ones]
    split
    · omega
    · split <;> omega


theorem pow3_pos (k : Nat) : 0 < 3^k := Nat.pow_pos (by decide)

theorem ones_shift {r k : Nat} (hr : r < 3^k) :
    ones (3^k+r) = 1 + ones r := by
  induction k generalizing r with
  | zero =>
    simp at hr
    subst r
    simpa using ones_push 0 1 (by decide)
  | succ k ih =>
    rw [Nat.pow_succ'] at hr ⊢
    have e := ih (r := r/3) (by omega)
    rw [show 3 * 3^k+r = 3*(3^k+r/3)+r%3 by omega, ones_push _ _ (by omega)]
    have t := ones_push (r/3) (r%3) (by omega)
    rw [Nat.div_add_mod] at t
    omega

theorem ones_prior (k : Nat) : ones (3^k-1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := pow3_pos k
    rw [Nat.pow_succ', show 3*3^k-1 = 3*(3^k-1)+2 by omega,
      ones_push _ _ (by omega), ih]
    rfl

theorem ones_twice (k : Nat) : ones (2*3^k) = 0 := by
  induction k with
  | zero => simpa using ones_push 0 2 (by decide)
  | succ k ih =>
    rw [Nat.pow_succ', show 2*(3*3^k) = 3*(2*3^k) by omega, ones_three, ih]

/-- Last integer below 3^k / 2. -/
def half (k : Nat) : Nat := 3^k/2

theorem half_exact (k : Nat) : 2*half k + 1 = 3^k := by
  unfold half
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ']; omega

theorem half_next (k : Nat) : half (k+1) = 3^k + half k := by
  have t := half_exact (k+1)
  have := half_exact k
  rw [Nat.pow_succ'] at t
  omega

theorem ones_half (k : Nat) : ones (half k) = k := by
  induction k with
  | zero => simp [half]
  | succ k ih =>
    have := half_exact k
    rw [half_next, ones_shift (by omega), ih]
    omega

/-- The only information about the carry argument needed for the count. -/
def FirstBand : Prop := ∀ {k m : Nat}, 3^k ≤ m → 2*m < 3*3^k → (Good m ↔ Low m)

section Main

theorem count_prefix (band : FirstBand) {k r : Nat} (hr : 2*r < 3^k) :
    2*count Good (3^k+r) = 2*count Good (3^k-1) + 2 + r + ones r := by
  have a := count_low (3^k-1)
  have b := count_low (3^k+r)
  rw [ones_prior] at a
  rw [ones_shift (by omega)] at b
  have e := count_agree (P := Good) (R := Low)
    (show 3^k-1 ≤ 3^k+r by omega) (fun i l u => band (k := k) (by omega) (by omega))
  omega

theorem count_band (band : FirstBand) (k : Nat) :
    4*count Good (half (k+1)) = 4*count Good (3^k-1) + 3^k + 2*k + 3 := by
  have := half_exact k
  have e := count_prefix band (k := k) (r := half k) (by omega)
  rw [ones_half] at e
  rw [half_next]
  omega

theorem count_prior_lower (band : FirstBand) (k : Nat) :
    3^k + 2*k*(k+2) ≤ 8*count Good (3^k-1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := half_exact (k+1)
    have h := count_ge (P := Good) (show half (k+1) ≤ 3^(k+1)-1 by omega)
    have t := count_band band k
    rw [Nat.pow_succ'] at h ⊢
    have e : 2*(k+1)*(k+1+2) = 2*k*(k+2)+4*k+6 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    rw [e]
    omega

theorem count_lower_scale (band : FirstBand) {k n : Nat} (l : 3^k ≤ n) (u : n < 3*3^k) :
    n + 6 + 2*k*(k+2) ≤ 8*count Good n := by
  have prev := count_prior_lower band k
  by_cases cut : 2*n < 3*3^k
  · have e := count_prefix band (k := k) (r := n-3^k) (by omega)
    rw [Nat.add_sub_of_le l] at e
    omega
  · have hh := half_exact (k+1)
    rw [Nat.pow_succ'] at hh
    have := count_ge (P := Good) (show half (k+1) ≤ n by omega)
    have t := count_band band k
    omega

theorem choose_scale (n : Nat) (hn : 0 < n) :
    ∃ k : Nat, 3^k ≤ n ∧ n < 3*3^k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨0, by simp [h], by simp [h]⟩
    obtain ⟨k,l,u⟩ := ih (by omega)
    by_cases h' : n+1 < 3*3^k
    · exact ⟨k, by omega, h'⟩
    exact ⟨k+1, by rw [Nat.pow_succ']; omega, by rw [Nat.pow_succ']; omega⟩

theorem count_lower (band : FirstBand) (n : Nat) (hn : 0 < n) :
    n+1 ≤ 8 * count Good n := by
  obtain ⟨k,l,u⟩ := choose_scale n hn
  have := count_lower_scale band l u
  omega


theorem ones_right {k n : Nat} (l : 2*3^k ≤ n) (u : n < 3*3^k) : ones n ≤ k := by
  induction k generalizing n with
  | zero =>
    simp at l u
    rw [show n = 2 by omega]
    exact Nat.le_of_eq (by simpa using ones_twice 0)
  | succ k ih =>
    rw [Nat.pow_succ'] at l u
    have := ih (n := n/3) (by omega) (by omega)
    rw [ones]
    split
    · omega
    · split <;> omega

theorem count_gap (k : Nat) : count Good (2*3^k) = count Good (half (k+1)) := by
  have hh := half_exact (k+1)
  rw [Nat.pow_succ'] at hh
  exact count_flat (by omega) (fun _ hl hu => gap (by omega) hu)

theorem count_incr {a b : Nat} (h : a ≤ b) :
    count Good b + count Low a ≤ count Good a + count Low b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a = b+1
    · simp [h']
    · have t := ih (by omega)
      have v : hit Good (b+1) ≤ hit Low (b+1) := by
        unfold hit
        split
        · next hg => simp [good_low hg]
        · exact Nat.zero_le _
      rw [count_succ Good b, count_succ Low b]
      omega



/-- Exact three-point identity after clearing denominators. -/
theorem exact_three (band : FirstBand) (k : Nat) :
    4*count Good (2*3^k) + 1 = 4*count Good (3^k) + 3^k + 2*k := by
  have t := count_prefix band (k := k) (r := 0) (pow3_pos k)
  simp only [Nat.add_zero, ones_zero] at t
  have c := count_band band k
  rw [count_gap]
  omega

/-- At scale Q the ratio at 3Q/2 exceeds the lesser of the ratios
at Q and 2Q by at least 1/12. The inequality is cleared by 12Q. -/
theorem oscillation (band : FirstBand) {k : Nat} (hk : 0 < k) :
    3^k + 6*min (2*count Good (3^k)) (count Good (2*3^k)) ≤
      8*count Good (half (k+1)) := by
  have t := exact_three band k
  rw [← count_gap]
  omega

/-- A direct failure of the Cauchy criterion at precision 1/12 on every
tail of the ordinary sequence indexed by positive integers. -/
theorem tail_separation (band : FirstBand) (N : Nat) :
    ∃ a b : Nat, N < a ∧ N < b ∧
      a*b + 12*(a*count Good b) ≤ 12*(b*count Good a) := by
  let k := N+1
  have large (j : Nat) : j < 3^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ']; omega
  have l := large k
  have lk : N < k := Nat.lt_succ_self N
  have ha := half_exact (k+1)
  rw [Nat.pow_succ'] at ha
  have t := oscillation band (k := k) (by omega)
  let a := half (k+1)
  let b := 3^k
  have ha' : 2*a+1 = 3*b := ha
  have step {r : Nat} (h : b+6*r ≤ 8*count Good a) :
      a*b+6*(a*r) ≤ 12*(b*count Good a) := by
    have e := Nat.mul_le_mul_left a h
    have v := Nat.mul_le_mul_right (count Good a) (show 8*a ≤ 12*b by omega)
    rw [Nat.mul_add, Nat.mul_left_comm a 6 r, Nat.mul_left_comm a 8] at e
    rw [Nat.mul_assoc, Nat.mul_assoc 12] at v
    exact Nat.le_trans e v
  have hn : N < b := Nat.lt_trans lk l
  have hn' : N < a := by omega
  change b + 6*min (2*count Good b) (count Good (2*b)) ≤ 8*count Good a at t
  by_cases e : 2*count Good b ≤ count Good (2*b)
  · rw [Nat.min_eq_left e] at t
    have u := step t
    rw [Nat.mul_left_comm a 2] at u
    exact ⟨a, b, hn', hn, by omega⟩
  · rw [Nat.min_eq_right (by omega)] at t
    have u := step t
    refine ⟨a, 2*b, hn', by omega, ?_⟩
    rw [Nat.mul_left_comm a 2, Nat.mul_assoc 2 b]
    omega

end Main

/-- Passes the two elementary obstructions. -/
def Candidate (m : Nat) : Prop :=
  Low m ∧ ∀ k : Nat, 3*3^k ≤ 2*m → 2*3^k < m

def Sporadic (m : Nat) : Prop := Candidate m ∧ ¬ Good m

theorem good_candidate {m : Nat} (h : Good m) : Candidate m := by
  refine ⟨good_low h, fun k hl => ?_⟩
  by_cases hu : m ≤ 2*3^k
  · exact False.elim (gap hl hu h)
  · omega

theorem count_candidate (n : Nat) :
    count Candidate n = count Good n + count Sporadic n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ, count_succ, count_succ, ih]
    by_cases h : Good (n+1)
    · simp [hit, h, good_candidate h, Sporadic, Nat.add_right_comm]
    · have he := hit_congr (P := Candidate) (R := Sporadic) (a := n+1) (b := n+1)
        (show Candidate (n+1) ↔ Sporadic (n+1) from ⟨fun c => ⟨c,h⟩, And.left⟩)
      have hz : hit Good (n+1) = 0 := by simp [hit,h]
      omega

theorem candidate_low {k m : Nat} (l : 2*3^k < m) (u : m ≤ half (k+2)) :
    Candidate m ↔ Low m := by
  refine ⟨And.left, fun h => ⟨h, fun j e => ?_⟩⟩
  by_cases t : j ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) t
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ j by omega)
    have hh := half_exact (k+2)
    rw [Nat.pow_succ'] at hh
    omega

theorem candidate_truncate {k n : Nat} (u : n ≤ 2*3^k) :
    count Candidate n = count Candidate (min n (half (k+1))) := by
  have hh := half_exact (k+1)
  rw [Nat.pow_succ'] at hh
  refine count_flat (by omega) (fun i l r c => ?_)
  have := c.2 k (by omega)
  omega

theorem candidate_interval {k n : Nat} (l : 2*3^k ≤ n) (u : n ≤ 6*3^k) :
    count Candidate n + count Low (2*3^k) =
      count Candidate (2*3^k) + count Low (min n (half (k+2))) := by
  have hh := half_exact (k+2)
  rw [Nat.pow_succ', Nat.pow_succ'] at hh
  rw [candidate_truncate (k := k+1) (by rw [Nat.pow_succ']; omega : n ≤ 2*3^(k+1))]
  exact count_agree (a := 2*3^k) (b := min n (half (k+2))) (by omega)
    (fun _ hl hu => candidate_low hl (by omega))

theorem candidate_base (k : Nat) :
    8*count Candidate (2*3^k) = 5*3^k + 1 + 2*(k+1)^2 := by
  induction k with
  | zero =>
    have c1 : Candidate 1 := by
      refine ⟨low_one 0, fun j h => ?_⟩
      have := pow3_pos j
      omega
    have c2 : ¬ Candidate 2 := fun c => low_two 0 c.1
    change 8*count Candidate (1+1) = 8
    rw [count_succ, count_succ]
    simp [count, hit, c1, c2]
  | succ k ih =>
    have hh := half_exact (k+2)
    rw [Nat.pow_succ', Nat.pow_succ'] at hh
    have t := candidate_interval (k := k) (n := 2*3^(k+1))
      (by rw [Nat.pow_succ']; omega) (by rw [Nat.pow_succ']; omega)
    rw [Nat.min_eq_right (by rw [Nat.pow_succ']; omega)] at t
    have b := count_low (half (k+2))
    rw [ones_half] at b
    have a := count_low (2*3^k)
    rw [ones_twice] at a
    have sq : (k+1+1)^2 = (k+1)^2+2*(k+1)+1 := by
      simp only [Nat.pow_two, Nat.mul_succ, Nat.succ_mul]
      omega
    rw [sq]
    rw [Nat.pow_succ'] at t ⊢
    omega

/-- Exact envelope. All unknown contributions occur in `count Sporadic n`. -/
theorem count_envelope {k n : Nat} (l : 2*3^k ≤ n) (u : n ≤ 6*3^k) :
    let m := min n (half (k+2))
    8*(count Good n + count Sporadic n) + 3*3^k =
      4*(m + ones m) + 1 + 2*(k+1)^2 := by
  dsimp only
  rw [← count_candidate]
  have c := candidate_interval l u
  have b := candidate_base k
  have a := count_low (2*3^k)
  rw [ones_twice] at a
  have := count_low (min n (half (k+2)))
  omega

end Cantor
