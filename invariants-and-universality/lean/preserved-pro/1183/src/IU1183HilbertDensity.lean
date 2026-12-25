module
public import IU1183ProductDensity
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Order.Archimedean
@[expose] public section
open Set Function Filter
open scoped Cardinal ENNReal lp Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

universe u v

/-- Finite sums of rational coordinate vectors are dense, also for
uncountably many coordinates. -/
theorem l2_rational_dense (I : Type u) :
    ∃ F : List (I × ℚ) → ℓ²(I, ℝ), DenseRange F := by
  let v (i : I) (r : ℝ) : ℓ²(I, ℝ) := lp.single 2 i r
  let F (l : List (I × ℚ)) : ℓ²(I, ℝ) :=
    l.foldr (fun p x => v p.1 p.2 + x) 0
  have cv (i : I) : Continuous (v i) := (lp.isometry_single (p := 2) (E := fun _ : I => ℝ) i).continuous
  refine ⟨F,?_⟩
  intro x
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
  apply Eventually.of_forall
  intro s
  change ∑ i ∈ s, v i (x i) ∈ closure (range F)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact subset_closure ⟨[],rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine map_mem_closure₂ (f := fun r z => v i r + z)
      (((cv i).comp continuous_fst).add continuous_snd) (Rat.denseRange_cast (x i)) ih ?_
    rintro _ ⟨q,rfl⟩ _ ⟨l,rfl⟩
    exact ⟨(i,q) :: l,rfl⟩

/-- On an infinite real Hilbert space the density equals the cardinality
of a Hilbert basis. This is the model space used for the dimension clause. -/
theorem l2_density (I : Type u) [Infinite I] : metricDensity ℓ²(I, ℝ) = #I := by
  apply le_antisymm
  · obtain ⟨F,hF⟩ := l2_rational_dense I
    refine ((metricDensity_isLeast _).2 ⟨_,hF,rfl⟩).trans (Cardinal.mk_range_le.trans ?_)
    have hi := Cardinal.aleph0_le_mk I
    have hq : #ℚ = ℵ₀ := le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk _)
    rw [Cardinal.mk_list_eq_max_mk_aleph0, Cardinal.mk_prod,Cardinal.lift_uzero,
      hq,Cardinal.lift_aleph0,Cardinal.mul_aleph0_eq hi,max_eq_left hi]
  · let v (i : I) : ℓ²(I, ℝ) := lp.single 2 i (1 : ℝ)
    have hsep (i j : I) (hne : i ≠ j) : (1 : ℝ) ≤ dist (v i) (v j) := by
      rw [dist_eq_norm]
      have h := lp.norm_apply_le_norm (by norm_num) (v i - v j) i
      rw [lp.coeFn_sub,Pi.sub_apply] at h
      have hii : v i i = 1 := lp.single_apply_self _ _ _
      have hji : v j i = 0 := lp.single_apply_ne _ _ _ hne
      rwa [hii,hji,sub_zero,norm_one] at h
    simpa only [Cardinal.lift_id] using
      mk_le_metricDensity_of_separated (f := v) zero_lt_one hsep

theorem hilbertBasis_density {I : Type u} [Infinite I] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis I ℝ H) :
    Cardinal.lift.{u} (metricDensity H) = Cardinal.lift.{v} #I := by
  rw [metricDensity_homeomorph b.repr.toHomeomorph, l2_density]

#print axioms l2_rational_dense
#print axioms l2_density
#print axioms hilbertBasis_density
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
