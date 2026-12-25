module
public import IU1183ReverseLow
public import IU1183HilbertAvoid
public import IU1183ReverseUpper
public import IU1183Stabilized
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

/-- Apply the vertical criterion a second time. The base is now the
Hilbert model and the entire original space is part of the fiber. -/
theorem ControlledCollapse.reverse_projection (h : ControlledCollapse.{w} Y) :
    let E := BoundaryHilbert Y
    NearHomeo (fun z : (E × Y) × MetricCone E => z.1.1) := by
  let : IsCompletelyMetrizableSpace Y := h.1.1.2.1
  let : Nonempty Y := h.1.1.1
  let := upgradeIsCompletelyMetrizable Y
  let E := BoundaryHilbert Y
  let : Nonempty (MetricCone E) := ⟨coneVertex E⟩
  let : IsCompletelyMetrizableSpace (MetricCone E) := Collapse.cone_complete E
  let I := (metricDensity Y).ord.ToType
  let : Infinite I :=
    Cardinal.infinite_iff.mpr (h.1.2.2.2.1.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨y₀⟩ := h.1.1.1
  have upper : Vertical.UpperControl (Prod.fst : E × Y → E) E :=
    reverse_upper h y₀ (fun D hD => hilbert_approx I h.triple_density
      (fun p : (E × Y) × E => p.1.1) continuous_fst.fst D hD) (reverse_bundle h y₀)
  have s := Vertical.criterion (reverse_low h y₀) upper
  have c : Continuous (fun z : (E × Y) × MetricCone E => z.1.1) := continuous_fst.fst
  exact ⟨c,(s.shrinks c).approx c (fun x => ⟨((x,y₀),coneVertex E),rfl⟩)⟩

/-- The two projections give the actual homeomorphism type at the
original density, with no manifold recognition hypothesis. -/
theorem ControlledCollapse.identification (h : ControlledCollapse.{w} Y) :
    Nonempty (Y ≃ₜ BoundaryHilbert Y) := by
  obtain ⟨e⟩ := h.stabilized
  obtain ⟨f,_⟩ := h.reverse_projection.2 univ (fun _ => Filter.univ_mem)
  exact ⟨e.trans f⟩

#check ControlledCollapse.reverse_projection
#check ControlledCollapse.identification
#print axioms ControlledCollapse.reverse_projection
#print axioms ControlledCollapse.identification
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

