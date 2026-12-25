module
public import IU1183SwapData
public import IU1183Localized
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra Representation
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1800000
universe w u v
variable {X : Type v} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {b : X → Cardinal.{u}}

/-- Use the original product topology, including when the roster is empty. -/
theorem reducedProduct_motion (hc : Countable (Varying μ b))
    (hs : ∀ i : Varying μ b, Splittable (μ.restrict {x | b x = i.1.1})) :
    LocalMotion (ReducedProduct μ b) := by
  let : Encodable (Varying μ b) := Encodable.ofCountable _
  let : MetricSpace (ReducedProduct μ b) := PiCountable.metricSpace
  exact SwapData.localMotion (reducedProduct_swapData hs)

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- Conjugate the same product motions to each of the two physical boundary carriers. -/
theorem BoundaryCriteria.motion (h : BoundaryCriteria.{w} P p μ) :
    LocalMotion (normBoundary P) ∧ LocalMotion (ambientWeakBoundary P) := by
  obtain ⟨b,_,hc,hs,⟨e,f,_⟩,_⟩ := h
  have m := reducedProduct_motion hc (fun i => (hs i).2.1)
  exact ⟨m.of_homeomorph e,m.of_homeomorph f⟩

theorem ChargeCriteria.motion {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
    {m : FinitePositiveEventCharge A} {h : A.events ⊆ B.events} (c : ChargeCriteria.{w} m h) :
    LocalMotion (normBoundary (liftLaw m h)) ∧ LocalMotion (ambientWeakBoundary (liftLaw m h)) :=
  c.2.1.motion

/-- Retain the exact extension problem and density in the occurrence clause. -/
theorem every_density_motion (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧
      metricDensity (normBoundary (liftLaw m h)) = κ ∧
      metricDensity (ambientWeakBoundary (liftLaw m h)) = κ ∧
      RecognitionData.{w} (normBoundary (liftLaw m h)) ∧
      RecognitionData.{w} (ambientWeakBoundary (liftLaw m h)) ∧
      LocalMotion (normBoundary (liftLaw m h)) ∧ LocalMotion (ambientWeakBoundary (liftLaw m h)) := by
  obtain ⟨Ω,A,B,m,h,hm,ha,c,dn,dw,cn,cw⟩ := every_density_recognition.{w} κ hκ
  exact ⟨Ω,A,B,m,h,hm,ha,c,dn,dw,cn,cw,c.motion⟩

#check reducedProduct_motion
#check BoundaryCriteria.motion
#check ChargeCriteria.motion
#check every_density_motion
#print axioms reducedProduct_motion
#print axioms BoundaryCriteria.motion
#print axioms ChargeCriteria.motion
#print axioms every_density_motion
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
