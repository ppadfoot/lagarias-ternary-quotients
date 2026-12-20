import Limits
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Shifted primitive exceptions. The complete layers are triangular,
and all ambiguity lies in a single layer. -/

open Finset
noncomputable section
namespace Cantor.Limits

def primitive (k : ℕ) := 621 * 3^(4*k) - 20
def shifted (p : Σ _ : ℕ, ℕ) := 3^p.2 * primitive p.1

theorem primitive_strict : StrictMono primitive := fun _ _ h => primitive_increasing h

theorem primitive_unit (k : ℕ) : ¬ 3 ∣ primitive k := by
  intro h
  have t := primitive_residue k
  unfold primitive at h
  have := Nat.mod_eq_zero_of_dvd h
  omega

theorem shifted_injective : Function.Injective shifted := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  change 3^s * primitive i = 3^t * primitive j at he
  have impossible {k n a b : ℕ} (h : a < b)
      (w : 3^a * primitive k = 3^b * primitive n) : False := by
    have d : 3^a * 3 ∣ 3^a * primitive k := by
      rw [w, ← pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
    exact primitive_unit k (Nat.dvd_of_mul_dvd_mul_left (pow3_pos a) d)
  have st : s = t := by
    rcases lt_trichotomy s t with h|h|h
    · exact (impossible h he).elim
    · exact h
    · exact (impossible h he.symm).elim
  subst t
  have ij := primitive_strict.injective (Nat.eq_of_mul_eq_mul_left (pow3_pos s) he)
  subst j
  rfl

theorem shifted_properties (p : Σ _ : ℕ, ℕ) :
    ¬ Good (shifted p) ∧ Walk.PositiveContent (shifted p) := by
  have eq : 3^(4*p.1) = 81^p.1 := by rw [pow_mul]; norm_num
  unfold shifted primitive
  rw [eq]
  exact Walk.separation p.1 p.2

theorem shifted_scale (p : Σ _ : ℕ, ℕ) :
    3^(p.2 + 4*p.1 + 5) < shifted p ∧ shifted p < 3^(p.2 + 4*p.1 + 6) := by
  obtain ⟨l,u⟩ := primitive_band p.1
  unfold shifted primitive
  rw [add_assoc, pow_add, add_assoc p.2 _ 6, pow_add 3 p.2 (4*p.1+6)]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (pow3_pos _),
    Nat.mul_lt_mul_of_pos_left u (pow3_pos _)⟩

def triangle (t : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (t/4 + 1)).sigma (fun k => range (t-4*k+1))

theorem mem_triangle {p : Σ _ : ℕ, ℕ} {t : ℕ} :
    p ∈ triangle t ↔ p.2 + 4*p.1 ≤ t := by
  simp only [triangle, mem_sigma, mem_range]
  omega

private theorem sum_rows {t m : ℕ} (h : 4*m ≤ t) :
    ∑ k ∈ range (m+1), (t-4*k+1) = (m+1)*(t+1-2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    rw [show t+1-2*m = t+1-2*(m+1)+2 by omega, Nat.mul_add,
      show m+1+1 = (m+1)+1 by rfl, Nat.add_mul (m+1) 1]
    omega

theorem triangle_size (t : ℕ) : (triangle t).card = (t/4+1)*(t+1-2*(t/4)) := by
  simp only [triangle, card_sigma, card_range]
  exact sum_rows (by omega)

theorem triangle_bounds (t : ℕ) :
    t^2 ≤ 8 * (triangle t).card ∧ 8 * (triangle t).card ≤ (t+4)^2 := by
  rw [triangle_size]
  have e : t = 4*(t/4)+t%4 := (Nat.div_add_mod t 4).symm
  have u : t%4 ≤ 3 := by omega
  have a : t+1-2*(t/4) = 2*(t/4)+t%4+1 := by omega
  rw [a]
  generalize t/4 = m at *
  generalize t%4 = r at *
  rw [e]
  constructor <;> nlinarith [Nat.mul_le_mul_right r u, sq_nonneg r]

/-- Every distinct shifted multiplier at most X, counted once. -/
def shiftedSet (X : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊X⌋₊+1)).filter (fun n => ∃ p, shifted p = n)

theorem shifted_mem {X : ℝ} (hx : 0 ≤ X) {n : ℕ} :
    n ∈ shiftedSet X ↔ (n:ℝ) ≤ X ∧ ∃ p, shifted p = n := by
  classical
  simp [shiftedSet, Nat.lt_succ_iff, Nat.le_floor_iff hx]

theorem real_scale {X : ℝ} (hx : 1 ≤ X) {t : ℕ}
    (ht : t = ⌊Real.log X / Real.log 3⌋₊) :
    (3:ℝ)^t ≤ X ∧ X < 3^(t+1) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have hp' : 0 < X := by linarith
  have hy : 0 ≤ Real.log X / Real.log 3 := div_nonneg (Real.log_nonneg hx) hp.le
  subst t
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hp', Real.log_pow]
    exact (le_div_iff₀ hp).mp (Nat.floor_le hy)
  · rw [← Real.log_lt_log_iff hp' (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)

/-- The only partially included layer has s+4k = t-5. -/
theorem shifted_sandwich {X : ℝ} (hx : 1 ≤ X) {t : ℕ}
    (ht : t = ⌊Real.log X / Real.log 3⌋₊) (hs : 6 ≤ t) :
    (triangle (t-6)).card ≤ (shiftedSet X).card ∧
    (shiftedSet X).card ≤ (triangle (t-5)).card := by
  obtain ⟨lo,hi⟩ := real_scale hx ht
  have nn : 0 ≤ X := by linarith
  constructor
  · rw [← card_image_of_injective _ shifted_injective]
    apply card_le_card
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have := mem_triangle.mp hp
    have e := (shifted_scale p).2.le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : p.2 + 4*p.1 + 6 ≤ t))
    exact (shifted_mem nn).mpr ⟨le_trans (by exact_mod_cast e) lo,p,rfl⟩
  · rw [← card_image_of_injective _ shifted_injective]
    apply card_le_card
    intro n hn
    obtain ⟨h,p,rfl⟩ := (shifted_mem nn).mp hn
    have lt : shifted p < 3^(t+1) := by exact_mod_cast h.trans_lt hi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp ((shifted_scale p).1.trans lt)
    exact mem_image.mpr ⟨p,mem_triangle.mpr (by omega),rfl⟩

theorem shifted_count {X : ℝ} (hx : 1 ≤ X) (hy : 7 ≤ Real.log X / Real.log 3) :
    let y := Real.log X / Real.log 3
    (y - 7)^2 ≤ 8 * ((shiftedSet X).card:ℝ) ∧
    8 * ((shiftedSet X).card:ℝ) ≤ (y - 1)^2 := by
  let y := Real.log X / Real.log 3
  let t := ⌊y⌋₊
  have hs : 7 ≤ t := Nat.le_floor (by norm_num; exact hy)
  obtain ⟨hl,hu⟩ := shifted_sandwich hx (t:=t) rfl (by omega)
  have lt : (t:ℝ) ≤ y := Nat.floor_le (by dsimp [y]; linarith)
  have ut : y < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have lt' : y-7 ≤ (↑(t-6) : ℝ) := by
    rw [Nat.cast_sub (by omega : 6 ≤ t)]; norm_num; linarith
  have ut' : (↑(t-5+4) : ℝ) ≤ y-1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 5 ≤ t)]; norm_num; linarith
  constructor
  · refine (pow_le_pow_left₀ (sub_nonneg.mpr hy) lt' 2).trans ?_
    exact_mod_cast (triangle_bounds _).1.trans (Nat.mul_le_mul_left 8 hl)
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ut' 2)
    exact_mod_cast (Nat.mul_le_mul_left 8 hu).trans (triangle_bounds _).2

end Cantor.Limits
