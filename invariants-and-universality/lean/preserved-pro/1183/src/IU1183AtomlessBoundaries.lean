module
public import IU1183Realization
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

/-- §11.8.3, geo:t:hilbert. The same charge carries the norm, Banach weak,
and weak-star descriptions. All sizes are independent of the test space
universe. The band clause uses the entire positive slice of an order-closed
ideal with the prescribed marginal. -/
theorem atomless_boundaries :
    (∀ {Ω : Type u} {A B : ConcreteSetAlgebra Ω} (m : FinitePositiveEventCharge A)
      [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events),
      ChargeCriteria.{w} m h ∧ BoundaryHilbertAlternative (liftLaw m h) ∧ PastingModel m h) ∧
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧ PastingModel m h ∧
      HilbertModel (normBoundary (liftLaw m h)) κ ∧
      HilbertModel (ambientWeakBoundary (liftLaw m h)) κ) ∧
    (∀ {S : Type u} {X : Type v} [MeasurableSpace S] [MeasurableSpace X]
      {μ : Measure X} [IsFiniteMeasure μ] {p : S → X} {H : Submodule ℝ (SignedMeasure S)},
      BandOnPositive H → Measurable p → Splittable μ → normBoundary (idealLaw H p μ) →
        BoundaryCriteria.{max w u} (idealLaw H p μ) p μ ∧
        BoundaryHilbertAlternative (idealLaw H p μ)) ∧
    (∀ {M I : Type*} [CompleteBooleanAlgebra M] [MetricSpace M]
    [ProbabilityAlgebra M] [DenselyOrdered M] (K : Set (I → M)), K.Nonempty →
    IsClosed K → Stable K →
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m (inclusion K) ∧ PastingModel m (inclusion K) ∧
      BoundaryHilbertAlternative (liftLaw m (inclusion K)) ∧
      ∃ e : K ≃ₜ WeakBoundary m (inclusion K),
        (∀ u t, (e u).values (event K t) = mass (t.eval u.1)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1)) := by
  refine ⟨?_,every_dimension.{w},?_,?_⟩
  · intro Ω A B m hm h
    exact charge_boundaries m h
  · intro S X _ _ μ _ p H h hp ha z
    exact ideal_hilbert.{w} h hp ha z
  · intro M I _ _ _ _ K hne hc hp
    exact closed_pasting_hilbert K hne hc hp

#check atomless_boundaries
#print axioms atomless_boundaries
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

