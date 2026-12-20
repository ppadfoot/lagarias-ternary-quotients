import MetricBase
import VarLen

/-!
Lengths, radii and weights of binary address cylinders. The radius is
the distance between any two members that choose different next blocks.
-/
noncomputable section
namespace Cantor.Walk.PrefixTree
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PiNat

def radius (l a b : ℕ) (t : Address) (n : ℕ) : ℝ≥0∞ :=
  rho^(l + len a b t n)

def weight (l a b : ℕ) (s : ℝ≥0) (t : Address) (n : ℕ) : ℝ≥0∞ :=
  (radius l a b t n)^(s:ℝ)

structure Code (F : Address → Ternary) (l a b : ℕ) : Prop where
  left : 0 < a
  right : 0 < b
  split : ∀ t u n, (∀ j, j < n → t j = u j) → t n ≠ u n →
    edist (F t) (F u) = radius l a b t n

variable {l a b : ℕ} {s : ℝ≥0} {F : Address → Ternary}

theorem from_digits {f : Address → Stream} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t u n, (∀ j, j < n → t j = u j) → t n ≠ u n →
       (∀ j, j < l+len a b t n → f t j = f u j) ∧ f t (l+len a b t n) ≠ f u (l+len a b t n)) :
    Code (fun t => ⟨f t⟩) l a b := by
  refine ⟨ha,hb,?_⟩
  intro t u n same ne
  obtain ⟨he,hne⟩ := h t u n same ne
  rw [edist_dist, Ternary.dist_split he hne, ENNReal.ofReal_pow (by norm_num)]
  rfl

theorem len_le (a b : ℕ) (t : Address) : Monotone (len a b t) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [len]
  exact Nat.le_add_right _ _

theorem len_ge (ha : 0 < a) (hb : 0 < b) (t : Address) (n : ℕ) : n ≤ len a b t n := by
  induction n with
  | zero => omega
  | succ n ih => rw [len]; split <;> omega

theorem len_prefix {t u : Address} {n : ℕ} (h : ∀ j, j < n → t j = u j) :
    len a b t n = len a b u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [len,len,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem radius_small (l : ℕ) (ha : 0 < a) (hb : 0 < b) (t : Address) (n : ℕ) :
    radius l a b t n ≤ rho^n :=
  pow_le_pow_of_le_one (zero_le _) rho_lt.le ((len_ge ha hb t n).trans (Nat.le_add_left _ _))

theorem weight_mono (l : ℕ) (s : ℝ≥0) (t : Address) {n m : ℕ} (h : n ≤ m) :
    weight l a b s t m ≤ weight l a b s t n :=
  ENNReal.rpow_le_rpow
    (pow_le_pow_of_le_one (zero_le _) rho_lt.le (Nat.add_le_add_left (len_le a b t h) l))
    s.coe_nonneg

theorem weight_prefix {t u : Address} {n : ℕ} (h : ∀ j, j < n → t j = u j) :
    weight l a b s t n = weight l a b s u n := by
  rw [weight,weight,radius,radius,len_prefix h]

def child (x : Address) (n : ℕ) (v : Bool) : Address :=
  fun i => if i = n then v else x i

theorem child_same (x : Address) (n : ℕ) (v : Bool) (i : ℕ) (hi : i < n) :
    child x n v i = x i := if_neg (by omega)

theorem split_weight (hs : Root a b s) (l : ℕ) (x : Address) (n : ℕ) :
    weight l a b s x n =
    weight l a b s (child x n true) (n+1) + weight l a b s (child x n false) (n+1) := by
  have eq (v : Bool) :
      weight l a b s (child x n v) (n+1) =
      weight l a b s x n * (rho ^ (if v then a else b)) ^ (s:ℝ) := by
    have last : child x n v n = v := if_pos rfl
    unfold weight radius
    rw [len,len_prefix (child_same x n v),last,← Nat.add_assoc,pow_add,
        ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg]
  rw [eq,eq,← mul_add]
  simp only [Bool.false_eq_true, if_false, if_true, root_cost hs, mul_one]

theorem Code.edist_le (h : Code F l a b) {t u : Address} {n : ℕ}
    (hu : ∀ j, j < n → t j = u j) : edist (F t) (F u) ≤ radius l a b t n := by
  by_cases e : t = u
  · rw [e,edist_self]; exact zero_le _
  have g : n ≤ firstDiff t u := le_of_not_gt fun lt => apply_firstDiff_ne e (hu _ lt)
  rw [h.split t u _ (fun j hj => apply_eq_of_lt_firstDiff hj) (apply_firstDiff_ne e)]
  exact pow_le_pow_of_le_one (zero_le _) rho_lt.le (Nat.add_le_add_left (len_le a b t g) _)

theorem Code.diam (h : Code F l a b) (x : Address) (n : ℕ) :
    EMetric.diam (F '' cylinder x n) ≤ radius l a b x n := by
  apply EMetric.diam_le
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
  have pt := (mem_cylinder_iff.mp ht)
  have pu := (mem_cylinder_iff.mp hu)
  rw [radius,← len_prefix pt]
  exact h.edist_le (fun j hj => (pt j hj).trans (pu j hj).symm)

theorem Code.compact (h : Code F l a b) : IsCompact (range F) := by
  have cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/3:ℝ) < 1)
    have mem : cylinder t n ∈ 𝓝 t :=
      (isOpen_cylinder (fun _ => Bool) t n).mem_nhds (self_mem_cylinder _ _)
    filter_upwards [mem] with u hu
    have e := (h.edist_le (mem_cylinder_iff.mp hu)).trans (radius_small l h.left h.right u n)
    rw [edist_dist, rho, ← ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at e
    exact e.trans_lt hn
  simpa only [Set.image_univ] using isCompact_univ.image cont

end Cantor.Walk.PrefixTree
