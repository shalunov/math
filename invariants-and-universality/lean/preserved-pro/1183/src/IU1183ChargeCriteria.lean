module
public import IU1183BoundaryCriteria
public import IU1183Predual
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology
open scoped ENNReal Cardinal symmDiff
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra Representation
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1700000
universe w u

section Charge
variable {Ω : Type u} {A B : ConcreteSetAlgebra Ω}

/-- The original extensions with all three topologies, the common underlying
laws, and the distance formulas at the actual finite mass. The last two
clauses separate zero mass from normalization at positive mass. -/
def ChargeCriteria (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events) : Prop :=
  Nonempty (normBoundary (liftLaw m h)) ∧
  BoundaryCriteria.{w} (liftLaw m h) (rawStoneRestrict A h) (stoneLaw m) ∧
  Bijective (normPoint (m := m) (h := h)) ∧
  (∀ x y : WeakBoundary m h, dist (normPoint x) (normPoint y) = 2 * eventTV x.law y.law) ∧
  (∀ {Z : Type w} [TopologicalSpace Z] (g : Z → WeakBoundary m h),
    Continuous g ↔ ∀ f : C(RawStoneSpace B,ℝ),
      Continuous fun z => ∫ y, f y ∂(stoneLaw (g z).law)) ∧
  (m.value ⟨univ,A.univ_mem⟩ = 0 →
    Nonempty (WeakBoundary m h ≃ₜ Unit) ∧ ∀ x y : WeakBoundary m h, eventTV x.law y.law = 0) ∧
  (m.value ⟨univ,A.univ_mem⟩ ≠ 0 →
    let r := (m.value ⟨univ,A.univ_mem⟩).toReal
    ∃ n : FinitePositiveEventCharge A,
      IsProbabilityMeasure (stoneLaw n) ∧ NullSingletonClass (stoneLaw n) ∧
      DenselyOrdered (EventMeasureAlgebra (stoneLaw n)) ∧
      ∃ K : Set (B.Event → EventMeasureAlgebra (stoneLaw n)),
        K.Nonempty ∧ IsClosed K ∧ Stable K ∧
        ∃ e : K ≃ₜ WeakBoundary m h,
          (∀ u E, (e u).values E = r * eventMass (u.1 E)) ∧
          ∀ u v, sSup (range fun E =>
            |((e u).law.value E).toReal - ((e v).law.value E).toReal|) =
            r * eventMass (⨆ i, u.1 i ∆ v.1 i))

theorem charge_criteria (m : FinitePositiveEventCharge A)
    [NullSingletonClass (stoneLaw m)] (h : A.events ⊆ B.events) : ChargeCriteria.{w} m h := by
  obtain ⟨hn,hc⟩ := atomless_charge m h
  exact ⟨hn,hc.criteria,normPoint_bijective,normPoint_dist,fun g => weakStar_predual_iff g,
    fun h0 => zero_boundary m h0 h,weakStar_finite m h⟩

end Charge

/-- The concrete fair-coin examples carry all the same properties. Both
boundary models use exactly the same signed law for each binary map. -/
theorem fair_coin_criteria (I : Type u) [Infinite I] :
    let μ := stoneLaw (coinCharge I)
    letI : IsProbabilityMeasure μ := stoneLaw_prob (coinCharge_probability I)
    let K := binary (EventMeasureAlgebra μ)
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    DenselyOrdered (EventMeasureAlgebra μ) ∧
    metricDensity (EventMeasureAlgebra μ) = #I ∧ metricDensity (MapSpace μ Bool) = #I ∧
    HilbertCriteria.{w} (MapSpace μ Bool) ∧
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m (inclusion K) ∧
      ∃ e : MapSpace μ Bool ≃ₜ normBoundary (liftLaw m (inclusion K)),
        ∃ f : MapSpace μ Bool ≃ₜ ambientWeakBoundary (liftLaw m (inclusion K)),
          (∀ a b, dist (e a) (e b) = 2 * dist a b) ∧
          (∀ a, (f a).1 = toWeakSpace ℝ _ (e a).1.1) ∧
          metricDensity (normBoundary (liftLaw m (inclusion K))) = #I ∧
          metricDensity (ambientWeakBoundary (liftLaw m (inclusion K))) = #I ∧
          HilbertCriteria.{w} (normBoundary (liftLaw m (inclusion K))) ∧
          HilbertCriteria.{w} (ambientWeakBoundary (liftLaw m (inclusion K))) := by
  let μ := stoneLaw (coinCharge I)
  let : IsProbabilityMeasure μ := stoneLaw_prob (coinCharge_probability I)
  let K := binary (EventMeasureAlgebra μ)
  obtain ⟨hp,hn,ho,hd,hb,m,hm,ha,e,f,he,hf,dn,dw⟩ := fair_coin_occurrence I
  have c := mapSpace_criteria.{w} μ (split_of_dense ho) (by rw [measure_univ]; exact zero_lt_one) Bool
  exact ⟨hp,hn,ho,hd,hb,c,m,hm,ha,charge_criteria m (inclusion K),e,f,he,hf,dn,dw,
    c.of_homeomorph e,c.of_homeomorph f⟩

/-- Quantification over infinite cardinals in the original universe, with
a single extension problem witnessing the density for both topologies. -/
theorem every_density_criteria (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (Ω : Type u) (A B : ConcreteSetAlgebra Ω) (m : FinitePositiveEventCharge A)
      (h : A.events ⊆ B.events),
      m.value ⟨univ,A.univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ChargeCriteria.{w} m h ∧
      metricDensity (normBoundary (liftLaw m h)) = κ ∧
      metricDensity (ambientWeakBoundary (liftLaw m h)) = κ ∧
      HilbertCriteria.{w} (normBoundary (liftLaw m h)) ∧
      HilbertCriteria.{w} (ambientWeakBoundary (liftLaw m h)) := by
  let I := κ.ord.ToType
  have hi : #I = κ := Cardinal.mk_ord_toType κ
  let : Infinite I := Cardinal.infinite_iff.mpr (hκ.trans_eq hi.symm)
  obtain ⟨_,_,_,_,_,_,m,hm,ha,hc,_,_,_,_,dn,dw,cn,cw⟩ := fair_coin_criteria.{w} I
  exact ⟨_,_,_,m,_,hm,ha,hc,dn.trans hi,dw.trans hi,cn,cw⟩

#check ChargeCriteria
#check every_density_criteria
#print axioms charge_criteria
#print axioms fair_coin_criteria
#print axioms every_density_criteria
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
