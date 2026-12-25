module
public import IU1183BoundaryHilbert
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

variable {Ω : Type u} {A B : ConcreteSetAlgebra Ω}

/-- The weak-star model, using event coordinates even at total mass zero.
The probability algebra is normalized and the distance retains the original mass. -/
def PastingModel (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events) : Prop :=
  let r := (m.value ⟨univ,A.univ_mem⟩).toReal
  ∃ (M : Type u) (_c : CompleteBooleanAlgebra M) (_d : MetricSpace M)
    (_p : ProbabilityAlgebra M), DenselyOrdered M ∧
    ∃ K : Set (B.Event → M), K.Nonempty ∧ IsClosed K ∧ Stable K ∧
      ∃ e : K ≃ₜ WeakBoundary m h,
        (∀ u E, (e u).values E = r * mass (u.1 E)) ∧
        ∀ u v, eventTV (e u).law (e v).law = r * mass (disagreement u.1 v.1)

theorem ChargeCriteria.pasting {m : FinitePositiveEventCharge A} {h : A.events ⊆ B.events}
    (c : ChargeCriteria.{w} m h) : PastingModel m h := by
  obtain ⟨_,_,_,_,_,hz,hp⟩ := c
  by_cases hm : m.value ⟨univ,A.univ_mem⟩ = 0
  · obtain ⟨⟨e⟩,he⟩ := hz hm
    let I := ULift.{u} ℕ
    let ν := stoneLaw (coinCharge I)
    let : IsProbabilityMeasure ν := stoneLaw_prob (coinCharge_probability I)
    let M := EventMeasureAlgebra ν
    have hd : DenselyOrdered M := (fair_coin_criteria.{0} I).2.2.1
    let t : B.Event → M := fun _ => ⊥
    let K := ({t} : Set (B.Event → M))
    have hs : Stable K := by
      intro a x hx y hy
      obtain rfl := mem_singleton_iff.mp hx
      obtain rfl := mem_singleton_iff.mp hy
      exact mem_singleton_iff.mpr (by funext i; simp [paste,t])
    let g := (Homeomorph.homeomorphOfUnique ({t} : Set (B.Event → M)) Unit).trans e.symm
    refine ⟨M,inferInstance,inferInstance,inferInstance,hd,K,singleton_nonempty _,isClosed_singleton,
      hs,g,fun u E => ?_,fun u v => ?_⟩
    · have h0 : (g u).law.value E = 0 :=
        le_antisymm (((g u).law.mono (u := E) (v := ⟨univ,B.univ_mem⟩) (subset_univ _)).trans_eq
          (((g u).extreme.1 ⟨univ,A.univ_mem⟩).trans hm)) bot_le
      simp [WeakBoundary.values,h0,hm]
    · simp [he,hm]
  · obtain ⟨n,hn,_,hd,K,hk,hc,hs,e,hv,ht⟩ := hp hm
    let : IsProbabilityMeasure (stoneLaw n) := hn
    exact ⟨EventMeasureAlgebra (stoneLaw n),inferInstance,inferInstance,eventProbability _,
      hd,K,hk,hc,hs,e,hv,ht⟩

theorem charge_boundaries (m : FinitePositiveEventCharge A) [NullSingletonClass (stoneLaw m)]
    (h : A.events ⊆ B.events) :
    ChargeCriteria.{w} m h ∧ BoundaryHilbertAlternative (liftLaw m h) ∧ PastingModel m h := by
  obtain ⟨c,a⟩ := charge_hilbert.{w} m h
  exact ⟨c,a,c.pasting⟩

#check PastingModel
#print axioms ChargeCriteria.pasting
#print axioms charge_boundaries
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

