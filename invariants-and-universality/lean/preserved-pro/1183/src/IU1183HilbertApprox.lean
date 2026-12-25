module
public import IU1183HilbertDecode
public import IU1183CollapseCopy
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
open scoped Cardinal lp ENNReal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1600000
universe u v
namespace HilbertApprox

/-- Two disjoint unit codes separate the approximating and avoiding
images, using a common late block for each pair of points. -/
theorem blocks_approx (I : Type u) [Infinite I] {D : Type u} [TopologicalSpace D]
    [IsCompletelyMetrizableSpace D] (hd : metricDensity D ≤ metricDensity ℓ²(I,ℝ))
    (f : D → Blocks ℓ²(I,ℝ)) (hf : Continuous f)
    (R : Set (Blocks ℓ²(I,ℝ) × Blocks ℓ²(I,ℝ))) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ g : D → Blocks ℓ²(I,ℝ), IsClosedEmbedding g ∧ (∀ x, (f x,g x) ∈ R) ∧
      StrongZ (range g) := by
  obtain ⟨e,he⟩ := universal I hd
  obtain ⟨r⟩ := block_homeo I
  obtain ⟨a,b,ha,hb,ua,ub,sep⟩ := tags I
  obtain ⟨g,hg,close,tail⟩ := tagged_embedding (a ∘ e) (ha.comp he) (fun x => ua _) f hf R hR
  refine ⟨g,hg,close,hg.isClosed_range,?_⟩
  intro S hS
  obtain ⟨h,hh,near,avoid⟩ := tagged_embedding (b ∘ r) (hb.comp r.isClosedEmbedding)
    (fun y => ub _) id continuous_id S hS
  refine ⟨h,hh.continuous,near,?_⟩
  rw [hh.isClosed_range.closure_eq]
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ ⟨x,heq⟩
  obtain ⟨j,⟨c,hc,ec⟩,⟨d,hd,ed⟩⟩ := ((tail x).and (avoid y)).exists
  have eq : c • a (e x) = d • b (r y) := ec.symm.trans (heq ▸ ed)
  have same := congrArg norm eq
  rw [norm_smul_of_nonneg hc.le,norm_smul_of_nonneg hd.le,ua,ub,mul_one,mul_one] at same
  subst d
  exact sep _ _ (smul_right_injective _ hc.ne' eq)

end HilbertApprox
open HilbertApprox

/-- Hilbert-space closed strong Z-embedding approximation with arbitrary
diagonal-neighborhood control at the given density bound. -/
theorem hilbert_approx (I : Type u) [Infinite I] {D : Type u} [TopologicalSpace D]
    [IsCompletelyMetrizableSpace D] (hd : metricDensity D ≤ metricDensity ℓ²(I,ℝ))
    (f : D → ℓ²(I,ℝ)) (hf : Continuous f)
    (R : Set (ℓ²(I,ℝ) × ℓ²(I,ℝ))) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    ∃ g : D → ℓ²(I,ℝ), IsClosedEmbedding g ∧ (∀ x, (f x,g x) ∈ R) ∧ StrongZ (range g) := by
  obtain ⟨r⟩ := block_homeo I
  let S := (fun p : Blocks ℓ²(I,ℝ) × Blocks ℓ²(I,ℝ) => (r p.1,r p.2)) ⁻¹' R
  have hS (y) : S ∈ 𝓝 (y,y) :=
    ((r.continuous.comp continuous_fst).prodMk (r.continuous.comp continuous_snd)).continuousAt
      (hR (r y))
  obtain ⟨g,hg,near,hz⟩ :=
    blocks_approx I hd (r.symm ∘ f) (r.symm.continuous.comp hf) S hS
  refine ⟨r ∘ g,r.isClosedEmbedding.comp hg,fun x => ?_,hz.comp r⟩
  have hh : (r (r.symm (f x)),r (g x)) ∈ R := near x
  rwa [r.apply_symm_apply] at hh

#print axioms HilbertApprox.blocks_approx
#print axioms hilbert_approx
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

