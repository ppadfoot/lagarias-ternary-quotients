import MetricTree

/-!
Weighted binary prefix covers. At the critical exponent a parent has
exactly the sum of its children's weights. A countable cover is pulled
back to address cylinders by taking the *first* affordable prefix.
The allowed cost includes an arbitrarily small summable margin, so
singletons need no separate convention.
-/
noncomputable section
namespace Cantor.Walk.PrefixTree
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PiNat
variable {l a b : ℕ} {s : ℝ≥0} {F : Address → Ternary}

private theorem finite_budget (hs : Root a b s) (l : ℕ) (r : ℕ → ℕ) (c : ℕ → Address)
    (m n : ℕ) (x : Address) (S : Finset ℕ)
    (cover : ∀ t ∈ cylinder x n, ∃ i ∈ S, t ∈ cylinder (c i) (r i))
    (depth : ∀ i ∈ S, r i ≤ n+m) :
    weight l a b s x n ≤ ∑ i ∈ S, weight l a b s (c i) (r i) := by
  induction m generalizing n x S with
  | zero =>
    obtain ⟨i,hi,e⟩ := cover x (self_mem_cylinder _ _)
    have h := weight_mono (a:=a) (b:=b) l s x (show r i ≤ n by simpa using depth i hi)
    rw [weight_prefix (mem_cylinder_iff.mp e)] at h
    exact h.trans (Finset.single_le_sum (f:=fun i => weight l a b s (c i) (r i))
      (fun _ _ => zero_le _) hi)
  | succ m ih =>
    by_cases h : ∃ i ∈ S, r i ≤ n ∧ x ∈ cylinder (c i) (r i)
    · obtain ⟨i,hi,d,e⟩ := h
      have u := weight_mono (a:=a) (b:=b) l s x d
      rw [weight_prefix (mem_cylinder_iff.mp e)] at u
      exact u.trans (Finset.single_le_sum (f:=fun i => weight l a b s (c i) (r i))
        (fun _ _ => zero_le _) hi)
    have next (v : Bool) :
        weight l a b s (child x n v) (n+1) ≤
          ∑ i ∈ S.filter (fun i => c i n = v), weight l a b s (c i) (r i) := by
      apply ih
      · intro t ht
        have e := mem_cylinder_iff.mp ht
        have low : ∀ j, j < n → t j = x j :=
          fun j hj => (e j (by omega)).trans (child_same x n v j hj)
        obtain ⟨i,hi,g⟩ := cover t (mem_cylinder_iff.mpr low)
        have gc := mem_cylinder_iff.mp g
        have hi' : n < r i := by
          apply lt_of_not_ge
          intro le
          exact h ⟨i,hi,le,mem_cylinder_iff.mpr fun j hj =>
            (low j (by omega)).symm.trans (gc j hj)⟩
        have key : c i n = v := (gc n hi').symm.trans
          ((e n (by omega)).trans (if_pos rfl))
        exact ⟨i, Finset.mem_filter.mpr ⟨hi,key⟩,g⟩
      · intro i hi
        have := depth i (Finset.mem_filter.mp hi).1
        omega
    rw [split_weight hs l x n]
    refine (add_le_add (next true) (next false)).trans_eq ?_
    simpa only [Bool.not_eq_true] using Finset.sum_filter_add_sum_filter_not
      S (fun i => c i n = true) (fun i => weight l a b s (c i) (r i))

private theorem countable_budget (hs : Root a b s) (l : ℕ) (r : ℕ → ℕ) (c : ℕ → Address)
    (cover : ∀ t : Address, ∃ i, t ∈ cylinder (c i) (r i)) :
    (rho^l)^(s:ℝ) ≤ ∑' i, weight l a b s (c i) (r i) := by
  have cov : (univ : Set Address) ⊆ ⋃ i, cylinder (c i) (r i) :=
    fun t _ => mem_iUnion.mpr (cover t)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun i => cylinder (c i) (r i))
    (fun i => PiNat.isOpen_cylinder (fun _ => Bool) (c i) (r i)) cov
  have covS (t : Address) : ∃ i ∈ S, t ∈ cylinder (c i) (r i) := by
    simpa only [mem_iUnion, exists_prop] using hS (mem_univ t)
  have bd (i : ℕ) (hi : i ∈ S) : r i ≤ 0 + S.sup r := by
    simpa only [zero_add] using (Finset.le_sup (f:=r) hi)
  have h := finite_budget hs l r c (S.sup r) 0 (fun _ => false) S (fun t _ => covS t) bd
  simpa only [weight,radius,len,Nat.add_zero] using h.trans (ENNReal.sum_le_tsum S)

private theorem Code.afford (h : Code F l a b) (hs : Root a b s)
    (U : Set Ternary) (ε : ℝ≥0∞) (hp : 0 < ε) :
    ∃ (x : Address) (n : ℕ), (∀ t, F t ∈ U → t ∈ cylinder x n) ∧
      weight l a b s x n ≤ (⨆ _ : U.Nonempty, EMetric.diam U ^ (s:ℝ)) + ε := by
  classical
  have tinywt (x : Address) : ∃ n, weight l a b s x n ≤ ε := by
    obtain ⟨n,hn⟩ := ((tiny hs.1).eventually (gt_mem_nhds hp)).exists
    exact ⟨n, (ENNReal.rpow_le_rpow (radius_small l h.left h.right x n)
      s.coe_nonneg).trans (le_of_lt hn)⟩
  by_cases e : ∃ x, F x ∈ U
  · obtain ⟨x,hx⟩ := e
    have ne : U.Nonempty := ⟨_,hx⟩
    let B := (⨆ _ : U.Nonempty, EMetric.diam U ^ (s:ℝ)) + ε
    have has : ∃ n, weight l a b s x n ≤ B := by
      obtain ⟨n,hn⟩ := tinywt x
      exact ⟨n, hn.trans (le_add_self)⟩
    refine ⟨x,Nat.find has,?_,Nat.find_spec has⟩
    intro t ht
    apply mem_cylinder_iff.mpr
    intro j hj
    by_cases he : x = t
    · rw [he]
    have ge : Nat.find has ≤ firstDiff x t := by
      apply Nat.find_min'
      have hdiam := EMetric.edist_le_diam_of_mem hx ht
      rw [h.split _ _ _ (fun j hj => apply_eq_of_lt_firstDiff hj) (apply_firstDiff_ne he)] at hdiam
      exact (ENNReal.rpow_le_rpow hdiam s.coe_nonneg).trans
        ((le_iSup (fun _ : U.Nonempty => EMetric.diam U ^ (s:ℝ)) ne).trans le_self_add)
    exact (apply_eq_of_lt_firstDiff (hj.trans_le ge)).symm
  · obtain ⟨n,hn⟩ := tinywt (fun _ => false)
    exact ⟨_,n,fun t ht => False.elim (e ⟨t,ht⟩),hn.trans le_add_self⟩

theorem Code.lower (h : Code F l a b) (hs : Root a b s) :
    (rho^l)^(s:ℝ) ≤ μH[(s:ℝ)] (range F) := by
  rw [hausdorffMeasure_apply]
  refine le_iSup_of_le (1:ℝ≥0∞) (le_iSup_of_le zero_lt_one ?_)
  refine le_iInf fun U => le_iInf fun cover => le_iInf fun _ => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hp _
  obtain ⟨δ,pδ,Sδ⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hp).ne' ℕ
  choose c r HC HW using fun i => h.afford hs (U i) (δ i) (ENNReal.coe_pos.mpr (pδ i))
  have cov (x : Address) : ∃ i, x ∈ cylinder (c i) (r i) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_range_self x))
    exact ⟨i,HC i x hi⟩
  refine (countable_budget hs l r c cov).trans ((ENNReal.tsum_le_tsum HW).trans ?_)
  rw [ENNReal.tsum_add]
  exact add_le_add le_rfl Sδ.le

end Cantor.Walk.PrefixTree
