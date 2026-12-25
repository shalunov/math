module
public import IU1183CollapseShrink
public import IU1183BingRelative
public import IU1183CollapseSpaceComplete
public import IU1183CollapseCopy
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Collapse
variable {Y : Type u} [MetricSpace Y]

def RelativeCollapse (K : Set Y) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  StrongZ (pr (E := E) ⁻¹' K : Set (Space K E)) ∧
    ∀ R : Set (Space K E × Space K E), (∀ b, R ∈ 𝓝 (b,b)) →
      ∃ f : (Y × MetricCone E) ≃ₜ Space K E,
        (∀ p, (project K p,f p) ∈ R) ∧ Set.EqOn f (project K) {p | p.2.val.1 = 0}

/-- The projection assertion used from the corrected B1, proved on these
bases by direct controlled straightening. All vertex points are retained. -/
theorem relative_collapse (h : RecognitionData.{w} Y) (m : LocalMotion Y)
    {K : Set Y} (hk : StrongZ K) (hn : K.Nonempty) :
    RelativeCollapse K (BoundaryHilbert Y) := by
  let E := BoundaryHilbert Y
  let : IsCompletelyMetrizableSpace Y := h.1.2.1
  let : IsCompletelyMetrizableSpace (MetricCone E) := cone_complete E
  let : IsCompletelyMetrizableSpace (Space K E) := complete K
  exact ⟨retained (HilbertCriteria.domains.{w,u} h.1).2.2 hk,
    (shrink h m hk hn).approx (continuous_project K) (onto K)⟩

#print axioms relative_collapse
end Collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

