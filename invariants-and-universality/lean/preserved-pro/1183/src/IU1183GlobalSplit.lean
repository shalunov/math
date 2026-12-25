module
public import IU1183ConeBase
public import IU1183CollarSplit
public import IU1183Sphere
public import IU1183PunctureFixed
@[expose] public section
open Set Function Filter Topology Metric
open scoped lp Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u
set_option maxHeartbeats 1200000

/-- Remove the vertex by a homeomorphism supported strictly below the
upper face, and then use the positive collar chart. -/
theorem global_split (I : Type u) [Infinite I] :
    ∃ L : MetricCone ℓ²(I,ℝ) ≃ₜ (ℓ²(I,ℝ) × ℓ²(I,ℝ)),
      ∀ h, L (Cone.rim h) = (h,0) := by
  obtain ⟨σ⟩ := sphere_homeo I
  obtain ⟨b,hb⟩ := cone_base σ
  let A := {q : MetricCone ℓ²(I,ℝ) | q.val.1 < 1}
  have ha : IsOpen A := isOpen_lt continuous_subtype_val.fst continuous_const
  let a : ℓ²(I,ℝ) ≃ₜ A := Homeomorph.unitBall.trans b.symm
  let f (x : ℓ²(I,ℝ)) := (a x).val
  have hf : IsOpenEmbedding f := ha.isOpenEmbedding_subtypeVal.comp a.isOpenEmbedding
  have h0 : (f 0).val.1 = 0 := by
    change (a 0).val.val.1 = 0
    rw [← hb]
    change ‖(b (b.symm (Homeomorph.unitBall 0))).val‖ = 0
    rw [b.apply_symm_apply,Homeomorph.coe_unitBall_apply_zero,norm_zero]
  have hr (x : ℓ²(I,ℝ)) : Cone.rim x ∉ range f := by
    rintro ⟨y,hy⟩
    have h : (f y).val.1 < 1 := (a y).property
    rw [hy] at h
    exact lt_irrefl (1:ℝ) h
  obtain ⟨d,hd⟩ := SphereChart.puncture_fixed (Infinite.natEmbedding I) hf
  have hs : ({f 0}ᶜ : Set (MetricCone ℓ²(I,ℝ))) = {q | 0 < q.val.1} := by
    ext q
    change q ≠ f 0 ↔ 0 < q.val.1
    constructor
    · intro h
      refine q.2.1.1.lt_of_ne (fun he => h (Subtype.ext ?_))
      exact (dist_eq_zero.mp ((Cone.vertex_dist q).trans he.symm)).trans
        (dist_eq_zero.mp ((Cone.vertex_dist (f 0)).trans h0)).symm
    · rintro h rfl
      exact h.ne' h0
  let r : MetricCone ℓ²(I,ℝ) ≃ₜ Cone.Positive ℓ²(I,ℝ) := d.trans (Homeomorph.setCongr hs)
  obtain ⟨L,hL,_⟩ := Tube.collar_split I σ
  refine ⟨r.trans L,fun h => ?_⟩
  exact (congrArg L (Subtype.ext (hd _ (hr h)) : r (Cone.rim h) =
    ⟨Cone.rim h,zero_lt_one⟩)).trans (hL h)

#check global_split
#print axioms global_split
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
