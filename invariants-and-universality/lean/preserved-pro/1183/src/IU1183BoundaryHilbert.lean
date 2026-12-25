module
public import IU1183HilbertModel
public import IU1183PrintedCollapse
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology
open scoped ENNReal Cardinal lp
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra Representation ProbabilityAlgebra
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1800000
universe w u v
variable {X : Type v} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {b : X → Cardinal.{u}}

/-- The positive, non-singleton discrete-label factor in line 1228. -/
theorem mapSpace_hilbert (ha : Splittable μ) (hp : 0 < μ univ)
    (J : Type u) [Nontrivial J] :
    HilbertModel (MapSpace μ J)
      (max (Cardinal.lift.{v} #J) (Cardinal.lift.{u} (metricDensity (EventMeasureAlgebra μ)))) := by
  obtain ⟨hd,c⟩ := mapSpace_collapse.{0} ha hp J
  exact c.model hd

/-- The actual heterogeneous product, with finite and singleton index types allowed. -/
theorem reducedProduct_hilbert (hc : Countable (Varying μ b)) (hn : Nonempty (Varying μ b))
    (hs : ∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) :
    ℵ₀ ≤ rosterDensity μ b ∧
      HilbertModel (ReducedProduct μ b) (Cardinal.lift.{u+1} (rosterDensity μ b)) := by
  obtain ⟨hi,hd,c⟩ := reducedProduct_collapse.{0} hc hn hs
  exact ⟨hi,c.model hd⟩

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- Both identifications can be chosen to agree pointwise on the same signed laws. -/
def BoundaryHilbertAlternative (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] : Prop :=
  ∃ e : normBoundary P ≃ₜ ambientWeakBoundary P,
    (∀ z, (e z).1 = toWeakSpace ℝ (SignedMeasure S) z.1.1) ∧
    ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ∨
      ∃ κ : Cardinal.{u}, HilbertModel (normBoundary P) κ ∧ HilbertModel (ambientWeakBoundary P) κ ∧
        ∃ f : normBoundary P ≃ₜ ℓ²(κ.ord.ToType,ℝ),
        ∃ g : ambientWeakBoundary P ≃ₜ ℓ²(κ.ord.ToType,ℝ), ∀ z, g (e z) = f z)

theorem BoundaryCollapse.hilbert (h : BoundaryCollapse.{w} P) :
    BoundaryHilbertAlternative P := by
  obtain ⟨⟨e,he⟩,hp | ⟨cn,cw,hd⟩⟩ := h
  · exact ⟨e,he,Or.inl hp⟩
  · obtain ⟨f⟩ := cn.identification
    exact ⟨e,he,Or.inr ⟨_,cn.model rfl,cw.model hd.symm,f,e.symm.trans f,fun z =>
      congrArg f (e.symm_apply_apply z)⟩⟩

theorem BoundaryCriteria.hilbert (h : BoundaryCriteria.{max w u} P p μ) :
    BoundaryHilbertAlternative P :=
  (BoundaryCriteria.collapse.{w} h).hilbert

theorem band_hilbert {I : Type*} (G : I → Measure S) [∀ i, IsFiniteMeasure (G i)]
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (allFullBandLiftLaw G p μ)) :
    BoundaryCriteria.{max w u} (allFullBandLiftLaw G p μ) p μ ∧
    BoundaryHilbertAlternative (allFullBandLiftLaw G p μ) := by
  have h := band_criteria.{max w u} G hp ha z
  exact ⟨h,h.hilbert⟩

theorem ideal_hilbert {H : Submodule ℝ (SignedMeasure S)} (h : BandOnPositive H)
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (idealLaw H p μ)) :
    BoundaryCriteria.{max w u} (idealLaw H p μ) p μ ∧
    BoundaryHilbertAlternative (idealLaw H p μ) := by
  have c := ideal_criteria.{max w u} h hp ha z
  exact ⟨c,c.hilbert⟩

/-- Retain the weak-star tests, normalization, and variation formula on
the original charge extensions as well as the Hilbert alternative in both topologies. -/
theorem charge_hilbert {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
    (m : FinitePositiveEventCharge A) [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events) :
    ChargeCriteria.{w} m h ∧ BoundaryHilbertAlternative (liftLaw m h) :=
  ⟨charge_criteria m h,(charge_criteria.{max w u} m h).2.1.hilbert⟩

#check mapSpace_hilbert
#check reducedProduct_hilbert
#check charge_hilbert
#check ideal_hilbert
#check band_hilbert
#print axioms mapSpace_hilbert
#print axioms reducedProduct_hilbert
#print axioms BoundaryCollapse.hilbert
#print axioms BoundaryCriteria.hilbert
#print axioms charge_hilbert
#print axioms ideal_hilbert
#print axioms band_hilbert
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

