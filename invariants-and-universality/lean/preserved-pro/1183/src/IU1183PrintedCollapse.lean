module
public import IU1183ControlledRim
public import IU1183PrintedScope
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
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra Representation ProbabilityAlgebra
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1800000
universe w u v
variable {X : Type v} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {b : X → Cardinal.{u}}

/-- The positive, non-singleton discrete-label factor in line 1228. -/
theorem mapSpace_collapse (ha : Splittable μ) (hp : 0 < μ univ)
    (J : Type u) [Nontrivial J] :
    metricDensity (MapSpace μ J) =
      max (Cardinal.lift.{v} #J) (Cardinal.lift.{u} (metricDensity (EventMeasureAlgebra μ))) ∧
    ControlledCollapse.{w} (MapSpace μ J) := by
  obtain ⟨hd,h⟩ := mapSpace_recognition.{w} ha hp J
  have s := mapSpace_swapData μ ha J
  exact ⟨hd,h.controlled s.localMotion s.pairMotion⟩

/-- The actual heterogeneous product, with finite and singleton index types allowed. -/
theorem reducedProduct_collapse (hc : Countable (Varying μ b)) (hn : Nonempty (Varying μ b))
    (hs : ∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) :
    ℵ₀ ≤ rosterDensity μ b ∧ metricDensity (ReducedProduct μ b) =
      Cardinal.lift.{u+1} (rosterDensity μ b) ∧ ControlledCollapse.{w} (ReducedProduct μ b) := by
  obtain ⟨hi,hd,h⟩ := reducedProduct_recognition.{w} hc hn hs
  exact ⟨hi,hd,h.controlled (reducedProduct_motion hc (fun i => (hs i).2.1))
    (reducedProduct_pairMotion hc (fun i => (hs i).2.1))⟩

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- The two topologies on the same extreme laws, with the point case
separated before invoking the approximation theorem. -/
def BoundaryCollapse (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] : Prop :=
  (∃ e : normBoundary P ≃ₜ ambientWeakBoundary P,
    ∀ z, (e z).1 = toWeakSpace ℝ (SignedMeasure S) z.1.1) ∧
  ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ∨
    (ControlledCollapse.{w} (normBoundary P) ∧ ControlledCollapse.{w} (ambientWeakBoundary P) ∧
      metricDensity (normBoundary P) = metricDensity (ambientWeakBoundary P)))

theorem BoundaryCriteria.collapse (h : BoundaryCriteria.{max w u} P p μ) :
    BoundaryCollapse.{w} P := by
  obtain ⟨e,hp | ⟨cn,cw,he⟩⟩ := BoundaryCriteria.recognition.{w} h
  · exact ⟨e,Or.inl hp⟩
  · exact ⟨e,Or.inr ⟨cn.controlled h.motion.1 h.pairMotion.1,
      cw.controlled h.motion.2 h.pairMotion.2,he⟩⟩

theorem band_collapse {I : Type*} (G : I → Measure S) [∀ i, IsFiniteMeasure (G i)]
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (allFullBandLiftLaw G p μ)) :
    BoundaryCriteria.{max w u} (allFullBandLiftLaw G p μ) p μ ∧
    BoundaryCollapse.{w} (allFullBandLiftLaw G p μ) := by
  have h := band_criteria.{max w u} G hp ha z
  exact ⟨h,h.collapse⟩

theorem ideal_collapse {H : Submodule ℝ (SignedMeasure S)} (h : BandOnPositive H)
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (idealLaw H p μ)) :
    BoundaryCriteria.{max w u} (idealLaw H p μ) p μ ∧
    BoundaryCollapse.{w} (idealLaw H p μ) := by
  have c := ideal_criteria.{max w u} h hp ha z
  exact ⟨c,c.collapse⟩

/-- Retain the weak-star tests, normalization, and variation formula on
the original charge extensions as well as both controlled cone collapses. -/
theorem charge_collapse {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
    (m : FinitePositiveEventCharge A) [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events) :
    ChargeCriteria.{w} m h ∧ BoundaryCollapse.{w} (liftLaw m h) :=
  ⟨charge_criteria m h,(charge_criteria.{max w u} m h).2.1.collapse⟩

/-- Every infinite cardinal occurs as the common density, with matching
real Hilbert model and the controlled cone collapse for both topologies. -/
theorem every_density_collapse (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧
      metricDensity (normBoundary (liftLaw m h)) = κ ∧
      metricDensity (ambientWeakBoundary (liftLaw m h)) = κ ∧
      ControlledCollapse.{w} (normBoundary (liftLaw m h)) ∧
      ControlledCollapse.{w} (ambientWeakBoundary (liftLaw m h)) := by
  obtain ⟨Ω,A,B,m,h,hm,ha,c,dn,dw,cn,cw,n,w'⟩ := every_density_motion.{w} κ hκ
  exact ⟨Ω,A,B,m,h,hm,ha,c,dn,dw,cn.controlled n c.2.1.pairMotion.1,
    cw.controlled w' c.2.1.pairMotion.2⟩

/-- The same charge which realizes a closed pasting space carries both
boundary topologies and the full finite-mass formula. -/
theorem closed_pasting_collapse {M I : Type*} [CompleteBooleanAlgebra M] [MetricSpace M]
    [ProbabilityAlgebra M] [DenselyOrdered M] (K : Set (I → M)) (hne : K.Nonempty)
    (hc : IsClosed K) (hp : Stable K) :
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m (inclusion K) ∧ BoundaryCollapse.{w} (liftLaw m (inclusion K)) ∧
      ∃ e : K ≃ₜ WeakBoundary m (inclusion K),
        (∀ u t, (e u).values (event K t) = mass (t.eval u.1)) ∧
        ∀ u v, eventTV (e u).law (e v).law = mass (disagreement u.1 v.1) := by
  obtain ⟨m,hm,ha,he⟩ := closed_pasting_realization K hne hc hp
  obtain ⟨ch,br⟩ := charge_collapse.{w} m (inclusion K)
  exact ⟨m,hm,ha,ch,br,he⟩

#print axioms closed_pasting_collapse

#check mapSpace_collapse
#check reducedProduct_collapse
#check charge_collapse
#check ideal_collapse
#check band_collapse
#check every_density_collapse
#print axioms mapSpace_collapse
#print axioms reducedProduct_collapse
#print axioms BoundaryCriteria.collapse
#print axioms charge_collapse
#print axioms ideal_collapse
#print axioms band_collapse
#print axioms every_density_collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

