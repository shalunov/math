module
public import IU1183ChargeJoin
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

/-- One probability charge and one extension problem realize the given
infinite dimension simultaneously in the two topologies. -/
theorem every_dimension (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧ PastingModel m h ∧
      HilbertModel (normBoundary (liftLaw m h)) κ ∧
      HilbertModel (ambientWeakBoundary (liftLaw m h)) κ := by
  obtain ⟨Ω,A,B,m,h,hm,ha,c,dn,dw,cn,cw⟩ := every_density_collapse.{w} κ hκ
  exact ⟨Ω,A,B,m,h,hm,ha,c,c.pasting,cn.model dn,cw.model dw⟩

/-- Realization with coordinates in any specified real Hilbert space,
commuting on the common signed laws. -/
theorem every_hilbert {I : Type u} [Infinite I] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis I ℝ H) :
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧ PastingModel m h ∧
      ∃ e : normBoundary (liftLaw m h) ≃ₜ ambientWeakBoundary (liftLaw m h),
        (∀ z, (e z).1 = toWeakSpace ℝ _ z.1.1) ∧
        ∃ f : normBoundary (liftLaw m h) ≃ₜ H,
        ∃ g : ambientWeakBoundary (liftLaw m h) ≃ₜ H, ∀ z, g (e z) = f z := by
  obtain ⟨Ω,A,B,m,h,hm,ha,c,k,hn,_⟩ := every_dimension.{w} (#I) (Cardinal.infinite_iff.mp ‹_›)
  obtain ⟨e,he⟩ := c.2.1.alternative.1
  obtain ⟨f⟩ := hn.of_basis b rfl
  exact ⟨Ω,A,B,m,h,hm,ha,c,k,e,he,f,e.symm.trans f,fun z => congrArg f (e.symm_apply_apply z)⟩

/-- The closed pasting converse for arbitrary powers, including the
specified readouts and the total variation formula on the same laws. -/
theorem closed_pasting_hilbert {M I : Type*} [CompleteBooleanAlgebra M] [MetricSpace M]
    [ProbabilityAlgebra M] [DenselyOrdered M] (K : Set (I → M)) (hne : K.Nonempty)
    (hc : IsClosed K) (hp : Stable K) :
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m (inclusion K) ∧ PastingModel m (inclusion K) ∧
      BoundaryHilbertAlternative (liftLaw m (inclusion K)) ∧
      ∃ e : K ≃ₜ WeakBoundary m (inclusion K),
        (∀ u t, (e u).values (event K t) = mass (t.eval u.1)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  obtain ⟨m,hm,ha,c,br,he⟩ := closed_pasting_collapse.{w} K hne hc hp
  exact ⟨m,hm,ha,c,c.pasting,br.hilbert,he⟩

#check every_dimension
#check every_hilbert
#check closed_pasting_hilbert
#print axioms every_dimension
#print axioms every_hilbert
#print axioms closed_pasting_hilbert
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

