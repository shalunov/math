module
public import IU1183BottomControl
public import IU1183ControlDefs
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000


/-- Low control with the full Y factor carried in the fiber. -/
theorem reverse_low {Y : Type u} [MetricSpace Y]
    (h : ControlledCollapse.{w} Y) (y₀ : Y) :
    let E := BoundaryHilbert Y
    Vertical.LowControl (Prod.fst : E × Y → E) E := by
  intro E
  let C := Homeomorph.prodAssoc E Y (MetricCone E)
  intro R hR
  obtain ⟨T,a,D,ht,_,_,ca,pa,la,dd,low⟩ := bottom_control h y₀ (univ : Set E)
    univ isClosed_univ isOpen_univ (subset_refl _) (Prod.map C.symm C.symm ⁻¹' R)
    (fun z => (C.symm.continuous.prodMap C.symm.continuous).continuousAt (hR (C.symm z)))
  refine ⟨(C.trans T).trans C.symm,a,D,fun z => ht (C z),ca,pa,la,dd,fun x => ?_⟩
  obtain ⟨U,hu,sub⟩ := low x
  exact ⟨U,hu,fun p q s hs t ht' z w u v =>
    (sub (C p) (C q) s hs t ht' z w (mem_univ _) (mem_univ _) u v).1⟩

#print axioms reverse_low
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

