module
public import IU1183FullProjection
import Mathlib.Topology.MetricSpace.Antilipschitz
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u
set_option maxHeartbeats 1400000
variable {Y : Type u} [TopologicalSpace Y]

/-- At positive depth the splitting is onto. Its two-sided distance
bounds give a homeomorphism for the ordinary product topology. -/
theorem hilbert_square (I : Type u) [Infinite I] :
    Nonempty (ℓ²(I,ℝ) ≃ₜ (ℓ²(I,ℝ) × ℓ²(I,ℝ))) := by
  obtain ⟨L⟩ := Shift.splitting I
  let t : Shift.Depth := ⟨1,zero_le_one⟩
  have ca : Continuous (L.expand t) := L.continuous_expand.comp (continuous_const.prodMk continuous_id)
  have ha : AntilipschitzWith 2 (L.expand t) :=
    AntilipschitzWith.of_le_mul_dist (fun x y => by simpa using (L.expand_bounds t x y).2)
  exact ⟨(ha.isEmbedding ca).toHomeomorphOfSurjective (L.expand_surj (s := t) zero_lt_one)⟩

theorem ControlledCollapse.absorb_model (h : ControlledCollapse.{w} Y) :
    Nonempty (Y ≃ₜ BoundaryHilbert Y × Y) := by
  let E := BoundaryHilbert Y
  let I := (metricDensity Y).ord.ToType
  let : Infinite I := Cardinal.infinite_iff.mpr
    (h.1.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨e,_⟩ := global_split I
  obtain ⟨a⟩ := hilbert_square I
  obtain ⟨f,_⟩ := h.projection.2 univ (fun _ => univ_mem)
  exact ⟨(f.symm.trans ((Homeomorph.refl Y).prodCongr (e.trans a.symm))).trans
    (Homeomorph.prodComm Y E)⟩

/-- The full domain of the reverse projection is homeomorphic to Y. -/
theorem ControlledCollapse.stabilized (h : ControlledCollapse.{w} Y) :
    let E := BoundaryHilbert Y
    Nonempty (Y ≃ₜ ((E × Y) × MetricCone E)) := by
  obtain ⟨e⟩ := h.absorb_model
  obtain ⟨f,_⟩ := h.projection.2 univ (fun _ => univ_mem)
  exact ⟨f.symm.trans (e.prodCongr (Homeomorph.refl _))⟩

/-- The reverse rim fits the same Hilbert dimension. -/
theorem ControlledCollapse.triple_density (h : ControlledCollapse.{w} Y) :
    let E := BoundaryHilbert Y
    metricDensity ((E × Y) × E) ≤ metricDensity E := by
  let E := BoundaryHilbert Y
  obtain ⟨e⟩ := h.absorb_model
  have he : metricDensity ((E × Y) × E) = metricDensity (Y × E) := by
    simpa only [Cardinal.lift_id] using metricDensity_homeomorph
      (e.symm.prodCongr (Homeomorph.refl E))
  exact (he.trans_le (model_product_density Y h.1.2.2.2.1)).trans_eq h.1.2.2.2.2.2.2.symm

#check ControlledCollapse.stabilized
#check ControlledCollapse.triple_density
#print axioms hilbert_square
#print axioms ControlledCollapse.absorb_model
#print axioms ControlledCollapse.stabilized
#print axioms ControlledCollapse.triple_density
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
