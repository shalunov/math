module
public import IU1183ProductProperties
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Homotopy.Contractible
@[expose] public section
open Set Function Topology TopologicalSpace unitInterval
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

set_option maxHeartbeats 700000
universe u
variable {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [Nonempty Y]

/-- Prescribe the identity and a constant at opposite ends of the cylinder.
Absolute extension supplies the homotopy on the whole cylinder. -/
theorem MetricExtensor.contractible (h : MetricExtensor.{u} Y) : ContractibleSpace Y := by
  classical
  let : MetricSpace Y := metrizableSpaceMetric Y
  let y : Y := Classical.arbitrary Y
  let A := {p : I × Y | p.1 = 0}
  let B := {p : I × Y | p.1 = 1}
  have hA : IsClosed A := isClosed_eq continuous_fst continuous_const
  have hB : IsClosed B := isClosed_eq continuous_fst continuous_const
  let f (p : I × Y) := if p.1 = 0 then p.2 else y
  have ha : EqOn f Prod.snd A := fun _ hp => ite_eq_left hp
  have hb : EqOn f (fun _ => y) B := fun _ hp =>
    ite_eq_right (fun e => zero_ne_one (e.symm.trans hp))
  have hf := (continuous_snd.continuousOn.congr ha).union_of_isClosed
    (continuousOn_const.congr hb) hA hB
  obtain ⟨g,hg,he⟩ := h (hA.union hB) _ (continuousOn_iff_continuous_domRestrict.mp hf)
  apply (contractible_iff_id_nullhomotopic Y).mpr
  refine ⟨y,⟨⟨⟨g,hg⟩,fun x => ?_,fun x => ?_⟩⟩⟩
  · exact (he ⟨(0,x),Or.inl rfl⟩).trans (ha (show (0,x) ∈ A from rfl))
  · exact (he ⟨(1,x),Or.inr rfl⟩).trans (hb (show (1,x) ∈ B from rfl))

theorem MetricExtensor.connected (h : MetricExtensor.{u} Y) : ConnectedSpace Y := by
  have : ContractibleSpace Y := h.contractible
  infer_instance

#print axioms MetricExtensor.contractible
#print axioms MetricExtensor.connected
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
