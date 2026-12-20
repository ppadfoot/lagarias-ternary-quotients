import MetricPadic
import MetricConstant

/-!
Critical Hausdorff measure, dimension, sharp comparison and the location
of branching for the intersection in the actual 3-adic integer ring.
Hausdorff measure uses the diameter convention, without any prefactor.
-/
noncomputable section
namespace Cantor.Walk
open scoped ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter PrefixTree
variable {M l c a b : ℕ}

local instance padicMeasurable : MeasurableSpace ℤ_[3] := borel _
local instance padicBorel : BorelSpace ℤ_[3] := ⟨rfl⟩

theorem padic_image_measure {S : Set Ternary} (h : S ⊆ Cset M) (d : ℝ≥0) :
    μH[(d:ℝ)] (padicEval '' S) = μH[(d:ℝ)] S := by
  have e := (padic_isometry h).hausdorffMeasure_image (.inl d.coe_nonneg) univ
  have eq := (isometry_subtype_coe (s:=S)).hausdorffMeasure_image (.inl d.coe_nonneg) univ
  rw [image_univ,Subtype.range_coe] at eq
  change μH[(d:ℝ)] ((padicEval ∘ Subtype.val) '' (univ : Set ↥S)) = _ at e
  rw [image_comp,image_univ,Subtype.range_coe] at e
  exact e.trans eq.symm

theorem padic_image_compact {S : Set Ternary} (h : S ⊆ Cset M) (hc : IsCompact S) :
    IsCompact (padicEval '' S) := by
  haveI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  have e := isCompact_univ.image (padic_isometry h).continuous
  change IsCompact ((padicEval ∘ Subtype.val) '' (univ : Set ↥S)) at e
  rwa [image_comp,image_univ,Subtype.range_coe] at e

theorem padic_shift (M t : ℕ) : padicSet (3^t*M) = padicSet M := by
  have e : Cset (3^t*M) = Cset M := Set.ext fun _ => admitted_shift t
  rw [← padic_image,← padic_image,e]

theorem padic_location (hm : 0 < M) :
    (Good M ↔ TwoReturns (Carry M) 0) ∧
    (0 < dimH (padicSet M) ↔ Branches M) ∧
    (0 < dimH (padicSet M) ↔ ¬ (padicSet M).Countable) := by
  have b := (dimension_location hm).2.1
  rw [← padic_dimH] at b
  refine ⟨good_iff_two_returns hm,b,?_,?_⟩
  · intro p h
    exact p.ne' (dimH_countable h)
  · intro h
    apply (padic_positive_iff_content hm).mpr
    apply (metric_location hm).2.2.mpr
    intro ct
    apply h
    rw [← padic_image]
    have cc : (Cset M).Countable := by
      obtain ⟨f,hf⟩ := ct
      let g : ↥(Cset M) → {u // Admitted M u} := fun x => ⟨x.val.digit,x.property⟩
      refine ⟨f ∘ g, ?_⟩
      intro x y he
      exact Subtype.ext (Ternary.ext (congrArg Subtype.val (hf _ _ he)))
    exact cc.image _

theorem padic_coincidence {k : ℕ} (u : 3^k ≤ M) (v : 2*M < 3*3^k) :
    (Good M ↔ 0 < dimH (padicSet M)) ∧ (0 < dimH (padicSet M) ↔ Low M) := by
  rw [padic_dimH]
  exact dimension_coincidence u v

theorem padic_separation (k t : ℕ) :
    let m := 3^t*(621*81^k-20)
    ¬ Good m ∧ 0 < dimH (padicSet m) := by
  dsimp only
  rw [padic_dimH]
  exact dimension_separation k t

/-- Prefix E, then read X or Y according to each successive address bit.
The values E, X and Y have fixed lengths l, a and b including padding. -/
def returnSet (l a b E X Y : ℕ) (ha : 0 < a) (hb : 0 < b) : Set ℤ_[3] :=
  range (fun t => padicEval ⟨joined l a b E X Y ha hb t⟩)

theorem padic_fixed_returns {M c l a b E X Y : ℕ}
    (entry : Returns.Path M 0 c l E) (xp : Returns.Path M c c a X)
    (yp : Returns.Path M c c b Y) (ex : X%3=0) (ey : Y%3=1)
    (ha : 0 < a) (hb : 0 < b) :
    let K := returnSet l a b E X Y ha hb
    K ⊆ padicSet M ∧ IsCompact K ∧
      ∃ d : ℝ≥0, Root a b d ∧ dimH K = d ∧ μH[(d:ℝ)] K = (rho^l)^(d:ℝ) := by
  obtain ⟨admitDigits,split⟩ := fixed_code entry xp yp ex ey ha hb
  let f := fun t => Ternary.mk (joined l a b E X Y ha hb t)
  have sub : range f ⊆ Cset M := by
    rintro _ ⟨t,rfl⟩
    exact admitDigits t
  have H : Code f l a b := from_digits ha hb split
  obtain ⟨d,hd⟩ := root_exists ha hb
  have e : returnSet l a b E X Y ha hb = padicEval '' range f := by
    exact Set.range_comp padicEval f
  dsimp only
  rw [e]
  refine ⟨?_,padic_image_compact sub H.compact,d,hd,
    (padic_image_dimH sub).trans (H.dimension hd),(padic_image_measure sub d).trans (H.measure hd)⟩
  rw [← padic_image]
  exact Set.image_mono sub

/-- Two arbitrary positive-length returns starting with 0 and 1
at the same carry, with a finite entry from zero. -/
theorem padic_return_dimension (h : Returns.Returns M c l a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ (K : Set ℤ_[3]) (d : ℝ≥0), K ⊆ padicSet M ∧ IsCompact K ∧
      Root a b d ∧ dimH K = d ∧ μH[(d:ℝ)] K = (rho^l)^(d:ℝ) := by
  obtain ⟨⟨E,entry⟩,⟨X,ex,xp⟩,⟨Y,ey,yp⟩⟩ := h
  obtain ⟨sub,hc,d,hd,dim,meas⟩ := padic_fixed_returns entry xp yp ex ey ha hb
  exact ⟨returnSet l a b E X Y ha hb,d,sub,hc,hd,dim,meas⟩

/-- Simultaneous sharp comparison for all k and all shifts. The measured
set K is the explicit two-return subsystem, not necessarily the entire
intersection. The measure depends on the entry length, the dimension
depends only on the two return lengths. -/
theorem padic_family_exact :
    ∃ θ : ℝ, 1 < θ ∧ θ^4 - θ^3 - 1 = 0 ∧
      ∀ k : ℕ, ∃ (K : Set ℤ_[3]) (d : ℝ≥0),
        (∀ t : ℕ, K ⊆ padicSet (3^t*(621*81^k-20))) ∧ IsCompact K ∧
        Root (4*k+3) (if k=0 then 12 else 12*k+6) d ∧ dimH K = d ∧
        μH[(d:ℝ)] K = (rho^(if k=0 then 10 else 12*k+8))^(d:ℝ) ∧
        Real.logb 3 θ / (4*(k:ℝ)+3) ≤ (d:ℝ) ∧
        ((d:ℝ) = Real.logb 3 θ / (4*(k:ℝ)+3) ↔ k=0) := by
  obtain ⟨θ,hθ,eq,bound⟩ := constant_bound
  refine ⟨θ,hθ,eq,?_⟩
  intro k
  obtain ⟨K,d,sub,hc,hd,dim,meas⟩ :=
    padic_return_dimension (Returns.returns k) (by omega) (by split <;> omega)
  refine ⟨K,d,?_,hc,hd,dim,meas,bound k d hd⟩
  intro t
  rwa [padic_shift]

end Cantor.Walk
