module
public import IU1183ControlDefs
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type w} [MetricSpace X]

/-- The vertical change gives condition 1.5(bi). The horizontal
control is chosen after the low region, and before the nested cutoffs. -/
theorem criterion {p : Y → X} (low : LowControl p E) (high : UpperControl p E) :
    NearShrinks (fun z : Y × MetricCone E => p z.1) := by
  intro R hR S hS
  obtain ⟨T,a,D,tp,ca,pa,la,dD,small⟩ := low R hR
  obtain ⟨F,K,r,hF,hr,er,hc⟩ := high (D ∩ S) (fun x => inter_mem (dD x) (hS x))
  obtain ⟨L,he,ctrl⟩ := slide hr (Prod.map T T ⁻¹' R)
    (fun z => (T.continuous.prodMap T.continuous).continuousAt (hR (T z))) a ca pa la
  refine ⟨T ∘ L ∘ F,(hF.post L).post T,?_,?_⟩
  · intro z
    change (p z.1,p (T (L (F z))).1) ∈ S
    rw [tp,he]
    exact (hc z).2
  intro x
  obtain ⟨U,hu,base⟩ := small x
  obtain ⟨V,hv,ray⟩ := ctrl x
  refine ⟨U ∩ V,inter_mem hu hv,?_⟩
  intro z w hz hw
  have c (t : Y × MetricCone E) : (p t.1, p (L (F t)).1) ∈ D := by
    rw [he]
    exact (hc t).1
  rcases ray (F z) (F w) (by rw [er]; exact hz.2) (by rw [er]; exact hw.2) with e | e
  · exact e
  refine base (L (F z)) (L (F w)) _ hz.1 _ hw.1 (c z) (c w) ?_ ?_
  · rw [he]; exact e.1
  · rw [he]; exact e.2

#print axioms criterion
#print axioms LowControl
#print axioms UpperControl
end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

