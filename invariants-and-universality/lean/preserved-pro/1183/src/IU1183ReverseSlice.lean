module
public import IU1183ReverseGraph
public import IU1183HilbertMotion
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u w
set_option maxHeartbeats 1400000

/-- Reverse slice identification. The free coordinate and both base
coordinates are encoded before the two point motions are applied.
The required control on the Hilbert coordinate holds everywhere. -/
theorem reverse_slice {Y : Type u} [TopologicalSpace Y] (h : ControlledCollapse.{w} Y) (y₀ : Y) :
    let E := BoundaryHilbert Y
    let A := (E × Y) × MetricCone E
    ∀ R : Set (E × E), (∀ x, R ∈ 𝓝 (x,x)) →
      ∃ D : Set (E × E), (∀ x, D ∈ 𝓝 (x,x)) ∧
        ∀ g : (E × Y) × E → E, IsClosedEmbedding g → (∀ p, (p.1.1,g p) ∈ D) →
          ∃ T : A ≃ₜ A,
            (∀ p, T (upper (E × Y) E p) = ((g p,y₀),coneVertex E)) ∧
            ∀ z, (z.1.1,(T z).1.1) ∈ R := by
  let I := (metricDensity Y).ord.ToType
  let E := BoundaryHilbert Y
  let : Infinite I := Cardinal.infinite_iff.mpr
    (h.1.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨L,hl⟩ := global_split I
  intro _ _ R hR
  obtain ⟨D,hD,s⟩ := hilbert_motion E R hR
  refine ⟨D,hD,fun g hg hd => ?_⟩
  obtain ⟨r,cr,er⟩ := Reverse.decode (HilbertCriteria.domains.{w,u} h.1.1).2.2 hg
  obtain ⟨T,et,mt,ct⟩ := s (fun z => (r z).1.1) (g ∘ r) cr.fst.fst
    (hg.continuous.comp cr) (fun z => hd (r z))
  obtain ⟨F,hF,hc⟩ := Reverse.graph_move g hg.continuous y₀ h.2.2.1 r cr er
    T et mt R ct (L (coneVertex E))
  let C := (Homeomorph.refl (E × Y)).prodCongr L
  refine ⟨(C.trans F).trans C.symm,fun p => ?_,fun z => hc (C z)⟩
  apply C.symm_apply_eq.mpr
  change F (p.1,L (Cone.rim p.2)) = ((g p,y₀),L (coneVertex E))
  rw [hl,hF p]

#check reverse_slice
#print axioms reverse_slice
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
