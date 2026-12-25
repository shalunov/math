module
public import IU1183GraphMove
public import IU1183GlobalSplit
public import IU1183PairMotion
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

/-- The second identification, for the full projection embedding with
its moving free coordinate. Place its image at the fixed vertex section. -/
theorem RecognitionData.slice_move (h : RecognitionData.{w} Y) (m : PairMotion Y)
    (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    let E := BoundaryHilbert Y
    ∃ D : Set (Y × Y), (∀ y, D ∈ 𝓝 (y,y)) ∧
      ∀ g : Y × E → Y, IsClosedEmbedding g → (∀ p, (p.1,g p) ∈ D) →
      ∃ T : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
        (∀ p : Y × E, T (upper Y E p) = (g p,coneVertex E)) ∧
        ∀ z, (z.1,(T z).1) ∈ R := by
  let : IsCompletelyMetrizableSpace Y := h.1.2.1
  let I := (metricDensity Y).ord.ToType
  let E := BoundaryHilbert Y
  let : Infinite I := Cardinal.infinite_iff.mpr
    (h.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨L,hl⟩ := global_split I
  obtain ⟨σ⟩ := sphere_homeo I
  obtain ⟨b,hb,_⟩ := h.unit_code σ
  obtain ⟨D,M,hd,cm,mi,me,mc⟩ := m R hR
  refine ⟨D,hd,fun g hg hgD => ?_⟩
  obtain ⟨F,hF,hc⟩ := Tube.move_graph g hg b hb (HilbertCriteria.domains.{w,u} h.1).2.2
    R M cm mi me (fun x k z => mc _ _ _ (hgD (x,k))) (L (coneVertex E))
  let C := (Homeomorph.refl Y).prodCongr L
  refine ⟨(C.trans F).trans C.symm,fun p => ?_,fun z => hc (C z)⟩
  apply C.symm_apply_eq.mpr
  change F (p.1,L (Cone.rim p.2)) = (g p,L (coneVertex E))
  rw [hl,hF p]

/-- Choose the frozen projection embedding with simultaneous horizontal
control of its ambient placement and of the projection homotopy. -/
theorem RecognitionData.place (h : RecognitionData.{w} Y) (m : PairMotion Y)
    (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    let E := BoundaryHilbert Y
    ∃ (g : Y × E → Y) (T : (Y × MetricCone E) ≃ₜ (Y × MetricCone E)),
      IsClosedEmbedding g ∧ StrongZ (range g) ∧
      (∀ p, T (upper Y E p) = (g p,coneVertex E)) ∧ (∀ z, (z.1,(T z).1) ∈ R) ∧
      ∃ H : (Y × E) × unitInterval → Y, Continuous H ∧
        (∀ p, H (p,0) = p.1) ∧ (∀ p, H (p,1) = g p) ∧ ∀ p t, (p.1,H (p,t)) ∈ R := by
  obtain ⟨D,hD,step⟩ := h.slice_move m R hR
  let U := {V : Set Y | IsOpen V ∧ V ×ˢ V ⊆ D ∩ R}
  have hu : ⋃₀ U = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨V,op,hy,sub⟩ := exists_nhds_square (inter_mem (hD y) (hR y))
    exact mem_sUnion.mpr ⟨V,⟨op,sub⟩,hy⟩
  obtain ⟨g,hg,hz,H,cH,h0,h1,sm⟩ := h.2.2.2.2.2.1 U (fun _ v => v.1) hu
  have ct (p t) : (p.1,H (p,t)) ∈ D ∩ R := by
    obtain ⟨V,hv,f⟩ := sm p
    have a := f 0
    rw [h0] at a
    exact hv.2 ⟨a,f t⟩
  obtain ⟨T,hT,hc⟩ := step g hg (fun p => (h1 p ▸ ct p 1 : (p.1,g p) ∈ D ∩ R).1)
  exact ⟨g,T,hg,hz,hT,hc,H,cH,h0,h1,fun p t => (ct p t).2⟩

#print axioms RecognitionData.slice_move
#print axioms RecognitionData.place
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

