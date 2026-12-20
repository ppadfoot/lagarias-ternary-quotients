import MetricTree

/-!
For the upper Hausdorff bound, split the root into the cylinders at
depth m. The radii tend uniformly to zero even with unequal lengths.
-/
noncomputable section
namespace Cantor.Walk.PrefixTree
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PiNat

variable {l a b : ℕ} {s : ℝ≥0} {F : Address → Ternary}

private theorem refine_cover (hs : Root a b s) (l : ℕ) (x : Address) (n m : ℕ) :
    ∃ B : Finset Address,
      (∀ y ∈ cylinder x n, ∃ t ∈ B, y ∈ cylinder t (n+m)) ∧
      (∑ t ∈ B, weight l a b s t (n+m)) ≤ weight l a b s x n := by
  classical
  induction m generalizing n x with
  | zero =>
    refine ⟨{x},fun y hy => ⟨x,Finset.mem_singleton_self _,hy⟩,?_⟩
    simp
  | succ m ih =>
    rw [show n+(m+1) = n+1+m by omega]
    obtain ⟨A,hA,wA⟩ := ih (child x n true) (n+1)
    obtain ⟨B,hB,wB⟩ := ih (child x n false) (n+1)
    refine ⟨A ∪ B,?_,?_⟩
    · intro y hy
      have hm : y ∈ cylinder (child x n (y n)) (n+1) := by
        apply mem_cylinder_iff.mpr
        intro j hj
        by_cases e : j = n
        · simp [child,e]
        · exact (mem_cylinder_iff.mp hy j (by omega)).trans (if_neg e).symm
      cases eq : y n with
      | true =>
        rw [eq] at hm
        obtain ⟨t,ht,ht'⟩ := hA y hm
        exact ⟨t,Finset.mem_union.mpr (.inl ht),ht'⟩
      | false =>
        rw [eq] at hm
        obtain ⟨t,ht,ht'⟩ := hB y hm
        exact ⟨t,Finset.mem_union.mpr (.inr ht),ht'⟩
    · rw [split_weight hs l x n]
      apply le_trans _ (add_le_add wA wB)
      rw [← Finset.sum_union_inter]
      exact le_self_add

/-- Cover the whole image at the sequence of scales 3^(-m). -/
theorem Code.upper (h : Code F l a b) (hs : Root a b s) :
    μH[(s:ℝ)] (range F) ≤ (rho^l)^(s:ℝ) := by
  classical
  let root : Address := fun _ => true
  choose B cover sum_le using fun m => refine_cover hs l root 0 m
  let U := fun (m : ℕ) (t : ↥(B m)) => F '' cylinder t.val (0+m)
  have size : ∀ᶠ m in atTop, ∀ t : ↥(B m), EMetric.diam (U m t) ≤ rho^m := by
    refine Eventually.of_forall fun m t => ?_
    apply (h.diam _ _).trans
    rw [Nat.zero_add]
    exact radius_small l h.left h.right t.val m
  have full : ∀ᶠ m in atTop, range F ⊆ ⋃ t, U m t := by
    refine Eventually.of_forall fun m => ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,ht,ht'⟩ := cover m x (by rw [cylinder_zero]; exact mem_univ _)
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,x,ht',rfl⟩
  apply (hausdorffMeasure_le_liminf_sum (s:ℝ) (range F) _
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one rho_lt) U size full).trans
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  refine Eventually.of_forall fun m => ?_
  have hsum : (∑ t : ↥(B m), weight l a b s t.val (0+m)) ≤ (rho^l)^(s:ℝ) := by
    rw [Finset.sum_coe_sort (B m) (fun t => weight l a b s t (0+m))]
    simpa only [weight,radius,len,Nat.add_zero] using sum_le m
  apply le_trans _ hsum
  exact Finset.sum_le_sum fun t _ => ENNReal.rpow_le_rpow (h.diam _ _) s.coe_nonneg

end Cantor.Walk.PrefixTree
