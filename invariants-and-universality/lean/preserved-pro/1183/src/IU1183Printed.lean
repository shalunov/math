module
public import IU1183Projection
public import IU1183ChargeCriteria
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

/-- The positive, non-singleton discrete-label factor in line 1228. -/
theorem mapSpace_recognition (ha : Splittable μ) (hp : 0 < μ univ)
    (J : Type u) [Nontrivial J] :
    metricDensity (MapSpace μ J) =
      max (Cardinal.lift.{v} #J) (Cardinal.lift.{u} (metricDensity (EventMeasureAlgebra μ))) ∧
    RecognitionData.{w} (MapSpace μ J) := by
  refine ⟨mapSpace_density ha hp J, HilbertCriteria.recognition (mapSpace_criteria μ ha hp J) ?_⟩
  rw [mapSpace_density ha hp]
  exact le_max_of_le_right (Cardinal.aleph0_le_lift.mpr (aleph0_le_eventDensity ha hp))

/-- The actual heterogeneous product, with finite and singleton index types allowed. -/
theorem reducedProduct_recognition (hc : Countable (Varying μ b)) (hn : Nonempty (Varying μ b))
    (hs : ∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) :
    ℵ₀ ≤ rosterDensity μ b ∧ metricDensity (ReducedProduct μ b) =
      Cardinal.lift.{u+1} (rosterDensity μ b) ∧ RecognitionData.{w} (ReducedProduct μ b) := by
  obtain ⟨hi,hd⟩ := reducedProduct_density hc hn hs
  exact ⟨hi,hd,HilbertCriteria.recognition (reducedProduct_criteria hc hn hs)
    ((Cardinal.aleph0_le_lift.mpr hi).trans_eq hd.symm)⟩

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- The two topologies on the same extreme laws, with the point case
separated before invoking the approximation theorem. -/
def BoundaryRecognition (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] : Prop :=
  (∃ e : normBoundary P ≃ₜ ambientWeakBoundary P,
    ∀ z, (e z).1 = toWeakSpace ℝ (SignedMeasure S) z.1.1) ∧
  ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ∨
    (RecognitionData.{w} (normBoundary P) ∧ RecognitionData.{w} (ambientWeakBoundary P) ∧
      metricDensity (normBoundary P) = metricDensity (ambientWeakBoundary P)))

theorem BoundaryCriteria.recognition (h : BoundaryCriteria.{max w u} P p μ) :
    BoundaryRecognition.{w} P := by
  obtain ⟨e,hp | ⟨cn,cw,hi,he⟩⟩ := h.alternative
  · exact ⟨e,Or.inl hp⟩
  · exact ⟨e,Or.inr ⟨cn.recognition hi,cw.recognition (hi.trans_eq he),he⟩⟩

theorem band_recognition {I : Type*} (G : I → Measure S) [∀ i, IsFiniteMeasure (G i)]
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (allFullBandLiftLaw G p μ)) :
    BoundaryCriteria.{max w u} (allFullBandLiftLaw G p μ) p μ ∧
    BoundaryRecognition.{w} (allFullBandLiftLaw G p μ) := by
  have h := band_criteria.{max w u} G hp ha z
  exact ⟨h,h.recognition⟩

theorem ideal_recognition {H : Submodule ℝ (SignedMeasure S)} (h : BandOnPositive H)
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (idealLaw H p μ)) :
    BoundaryCriteria.{max w u} (idealLaw H p μ) p μ ∧
    BoundaryRecognition.{w} (idealLaw H p μ) := by
  have c := ideal_criteria.{max w u} h hp ha z
  exact ⟨c,c.recognition⟩

/-- Retain the weak-star tests, normalization, and variation formula on
the original charge extensions as well as both strong approximation proofs. -/
theorem charge_recognition {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
    (m : FinitePositiveEventCharge A) [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events) :
    ChargeCriteria.{w} m h ∧ BoundaryRecognition.{w} (liftLaw m h) :=
  ⟨charge_criteria m h,(charge_criteria.{max w u} m h).2.1.recognition⟩

/-- Every infinite cardinal occurs as the common density, with matching
real Hilbert model and the projection approximation for both topologies. -/
theorem every_density_recognition (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧
      metricDensity (normBoundary (liftLaw m h)) = κ ∧
      metricDensity (ambientWeakBoundary (liftLaw m h)) = κ ∧
      RecognitionData.{w} (normBoundary (liftLaw m h)) ∧
      RecognitionData.{w} (ambientWeakBoundary (liftLaw m h)) := by
  obtain ⟨Ω,A,B,m,h,hm,ha,_,dn,dw,cn,cw⟩ := every_density_criteria.{max w u} κ hκ
  exact ⟨Ω,A,B,m,h,hm,ha,charge_criteria m h,dn,dw,cn.recognition (hκ.trans_eq dn.symm),
    cw.recognition (hκ.trans_eq dw.symm)⟩

#check mapSpace_recognition
#check reducedProduct_recognition
#check charge_recognition
#check ideal_recognition
#check band_recognition
#check every_density_recognition
#print axioms mapSpace_recognition
#print axioms reducedProduct_recognition
#print axioms BoundaryCriteria.recognition
#print axioms charge_recognition
#print axioms ideal_recognition
#print axioms band_recognition
#print axioms every_density_recognition
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
