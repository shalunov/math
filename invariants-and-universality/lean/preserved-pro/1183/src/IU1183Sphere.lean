module
public import IU1183SpherePole
public import IU1183SphereDelete
@[expose] public section
open Set Function Topology Metric
open scoped Cardinal lp ENNReal Classical RealInnerProductSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open SphereChart
set_option maxHeartbeats 1400000
universe u

theorem sphere_option (I : Type u) [Infinite I] :
    Nonempty (ℓ²(I,ℝ) ≃ₜ (Metric.sphere (0 : ℓ²(Option I,ℝ)) 1)) := by
  let S := sphere (0 : ℓ²(Option I,ℝ)) 1
  let v : S := ⟨pole I,mem_sphere_zero_iff_norm.mpr (pole_norm I)⟩
  let f := (stereographic (pole_norm I)).symm ∘ (hyperplane I).symm
  have hf : IsOpenEmbedding f := (isOpenEmbedding_stereographic_symm (pole_norm I)).comp
    (hyperplane I).symm.toHomeomorph.isOpenEmbedding
  have hr : range f = {v}ᶜ := by
    unfold f
    rw [range_comp,(hyperplane I).symm.surjective.range_eq,image_univ]
    exact range_stereographic_symm (pole_norm I) v.property
  have hn : -v ≠ v := by
    intro h
    have a := congrArg (fun w : S => w.val none) h
    change (-pole I) none = pole I none at a
    rw [lp.coeFn_neg,Pi.neg_apply,pole,lp.single_apply_self] at a
    norm_num at a
  have he : f 0 = -v := by
    have hx : -v ∈ (stereographic (pole_norm I)).source := by
      rw [stereographic_source]
      exact hn
    change (stereographic (pole_norm I)).symm ((hyperplane I).symm 0) = -v
    rw [map_zero]
    have h : (stereographic (pole_norm I)) (-v) = 0 := stereographic_apply_neg v
    rw [← h]
    exact (stereographic (pole_norm I)).left_inv hx
  let g := (Homeomorph.neg (↑S)) ∘ f
  have hg : IsOpenEmbedding g := (Homeomorph.neg (↑S)).isOpenEmbedding.comp hf
  have hg' : range g = {f 0}ᶜ := by
    unfold g
    rw [range_comp,hr,he]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ h
      exact hy (neg_injective (show -y = -v from h))
    · intro h
      exact ⟨-x,fun h' => h (by
        change -x = v at h'
        rw [← h',neg_neg]; exact mem_singleton x),neg_neg x⟩
  obtain ⟨p⟩ := puncture (Infinite.natEmbedding I) hf
  exact ⟨(hg.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hg')).trans p.symm⟩

/-- Infinite real Hilbert space as the space of directions of its own
norm, via the puncture inside a stereographic chart. -/
theorem sphere_homeo (I : Type u) [Infinite I] :
    Nonempty (ℓ²(I,ℝ) ≃ₜ (Metric.sphere (0 : ℓ²(I,ℝ)) 1)) := by
  obtain ⟨a⟩ := Cardinal.eq.mp (show #(Option I) = #I by
    rw [Cardinal.mk_option,Cardinal.add_one_eq (Cardinal.aleph0_le_mk I)])
  let r := l2_reindex_iso a
  obtain ⟨h⟩ := sphere_option I
  refine ⟨h.trans (r.toHomeomorph.subtype ?_)⟩
  intro x
  change x ∈ sphere 0 1 ↔ r x ∈ sphere 0 1
  rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,r.norm_map]

#print axioms sphere_option
#print axioms sphere_homeo
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
