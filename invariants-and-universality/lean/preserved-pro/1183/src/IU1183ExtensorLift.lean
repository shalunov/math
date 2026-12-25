module
public import IU1183ProductProperties
import Mathlib.Topology.MetricSpace.Basic
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open Set Function Topology
universe w u v

/-- The same target admits extensions in every smaller domain universe.
Lift the domain, then restrict the extended map along the inverse lift. -/
theorem MetricExtensor.lower {Y : Type v} [TopologicalSpace Y]
    (h : MetricExtensor.{max w u} Y) : MetricExtensor.{w} Y := by
  intro D _ A hA f hf
  let B : Set (ULift.{u} D) := ULift.down ⁻¹' A
  let q (x : B) : A := ⟨x.val.down,x.2⟩
  have hb : IsClosed B := hA.preimage continuous_uliftDown
  have hq : Continuous q :=
    (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
  obtain ⟨g,hg,he⟩ := h hb (f ∘ q) (hf.comp hq)
  exact ⟨g ∘ ULift.up,hg.comp continuous_uliftUp,fun x => he ⟨ULift.up x.val,x.2⟩⟩

/-- Instantiate extension on the test domain, on the real line and on
the target universe, all on a single chosen boundary. -/
theorem HilbertCriteria.domains {Y : Type u} [TopologicalSpace Y]
    (h : HilbertCriteria.{max w u} Y) :
    HilbertCriteria.{w} Y ∧ MetricExtensor.{0} Y ∧ MetricExtensor.{u} Y :=
  ⟨⟨h.1,h.2.1,h.2.2.1,MetricExtensor.lower.{w,u} h.2.2.2.1,h.2.2.2.2⟩,
    MetricExtensor.lower.{0,max w u} h.2.2.2.1,MetricExtensor.lower.{u,w} h.2.2.2.1⟩

#check HilbertCriteria.domains
#print axioms MetricExtensor.lower
#print axioms HilbertCriteria.domains
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
