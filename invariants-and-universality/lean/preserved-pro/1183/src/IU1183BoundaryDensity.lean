module
public import IU1183ProductDensity
public import IU1183MapDensity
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
set_option maxHeartbeats 1400000

universe u v
variable {X : Type v} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {b : X → Cardinal.{u}}

/-- The printed maximum on a positive stratum with at least two labels. -/
def stratumDensity (μ : Measure X) [IsFiniteMeasure μ] (b : X → Cardinal.{u})
    (i : Varying μ b) : Cardinal.{max u v} :=
  max (Cardinal.lift.{v} i.1.1) (Cardinal.lift.{u}
    (metricDensity (EventMeasureAlgebra (μ.restrict {x | b x = i.1.1}))))

/-- The supremum in the printed countable product argument. -/
def rosterDensity (μ : Measure X) [IsFiniteMeasure μ] (b : X → Cardinal.{u}) :
    Cardinal.{max u v} := ⨆ i, stratumDensity μ b i

theorem reducedProduct_density (hc : Countable (Varying μ b)) (hn : Nonempty (Varying μ b))
    (hs : ∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) :
    ℵ₀ ≤ rosterDensity μ b ∧ metricDensity (ReducedProduct μ b) =
      Cardinal.lift.{u+1} (rosterDensity μ b) := by
  let Y (i : Varying μ b) := MapSpace (μ.restrict {x | b x = i.1.1}) i.1.1.ord.ToType
  have hi (i : Varying μ b) : Nontrivial i.1.1.ord.ToType := by
    obtain ⟨_,_,h₂,he⟩ := hs i
    exact ⟨Cardinal.two_le_iff.mp (h₂.trans_eq he.symm)⟩
  have hne (i : Varying μ b) : Nonempty (Y i) := by
    obtain ⟨j,_,_⟩ := (hi i).exists_pair_ne
    exact ⟨mkLabel _ (LabelFn.constant X j)⟩
  have hdim (i : Varying μ b) : metricDensity (Y i) = stratumDensity μ b i := by
    obtain ⟨hp,ha,_,he⟩ := hs i
    unfold Y stratumDensity
    rw [mapSpace_density ha hp,he]
  have hinf (i : Varying μ b) : ℵ₀ ≤ stratumDensity μ b i :=
    le_max_of_le_right (Cardinal.aleph0_le_lift.mpr
      (aleph0_le_eventDensity (hs i).2.1 (hs i).1))
  have hb : BddAbove (range (stratumDensity μ b)) := Cardinal.bddAbove_of_small
  refine ⟨le_ciSup_of_le hb hn.some (hinf _),?_⟩
  change metricDensity (∀ i, Y i) = _
  rw [metricDensity_pi Y (fun i => (hinf i).trans_eq (hdim i).symm),rosterDensity,
    Cardinal.lift_iSup hb]
  exact iSup_congr (fun i => congrArg Cardinal.lift (hdim i))

theorem transfer_rosterDensity {Z : Type u} [TopologicalSpace Z]
    (h : metricDensity (ReducedProduct μ b) = Cardinal.lift.{u+1} (rosterDensity μ b))
    (e : ReducedProduct μ b ≃ₜ Z) : Cardinal.lift.{v} (metricDensity Z) = rosterDensity μ b := by
  have he := metricDensity_homeomorph e
  rw [Cardinal.lift_id'.{u,max (u+1) v},h] at he
  apply Cardinal.lift_inj.{max u v,u+1}.mp
  rw [Cardinal.lift_lift]
  exact he.symm

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- Both topologies on the same signed laws, at the original type-zero field.
The point criterion is retained separately from the nonempty supremum. -/
theorem StratumModels.density (h : StratumModels P p μ) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      Countable (Varying μ b) ∧
      (∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
        0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) ∧
      (∃ e : ReducedProduct μ b ≃ₜ normBoundary P,
        ∃ w : ReducedProduct μ b ≃ₜ ambientWeakBoundary P,
          ∀ v, (w v).1 = toWeakSpace ℝ (SignedMeasure S) (e v).1.1) ∧
      (IsEmpty (Varying μ b) ↔ μ {x | 2 ≤ b x} = 0) ∧
      ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ↔
        μ {x | 2 ≤ b x} = 0) ∧
      (Nonempty (Varying μ b) → ℵ₀ ≤ rosterDensity μ b ∧
        Cardinal.lift.{v} (metricDensity (normBoundary P)) = rosterDensity μ b ∧
        Cardinal.lift.{v} (metricDensity (ambientWeakBoundary P)) = rosterDensity μ b) := by
  obtain ⟨b,hb,hc,hs,⟨e,w,hw⟩,he,hp⟩ := h
  refine ⟨b,hb,hc,hs,⟨e,w,hw⟩,he,hp,fun hn => ?_⟩
  obtain ⟨hi,hd⟩ := reducedProduct_density hc hn hs
  exact ⟨hi,transfer_rosterDensity hd e,transfer_rosterDensity hd w⟩

/-- For every infinite cardinal, one added binary coordinate gives precisely
that density in both topologies, with the same law for each label map. -/
theorem fair_coin_occurrence (I : Type u) [Infinite I] :
    let μ := stoneLaw (coinCharge I)
    letI : IsProbabilityMeasure μ := stoneLaw_prob (coinCharge_probability I)
    let K := binary (EventMeasureAlgebra μ)
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    DenselyOrdered (EventMeasureAlgebra μ) ∧
    metricDensity (EventMeasureAlgebra μ) = #I ∧ metricDensity (MapSpace μ Bool) = #I ∧
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ∃ e : MapSpace μ Bool ≃ₜ normBoundary (liftLaw m (inclusion K)),
        ∃ w : MapSpace μ Bool ≃ₜ ambientWeakBoundary (liftLaw m (inclusion K)),
          (∀ a b, dist (e a) (e b) = 2 * dist a b) ∧
          (∀ a, (w a).1 = toWeakSpace ℝ _ (e a).1.1) ∧
          metricDensity (normBoundary (liftLaw m (inclusion K))) = #I ∧
          metricDensity (ambientWeakBoundary (liftLaw m (inclusion K))) = #I := by
  let μ := stoneLaw (coinCharge I)
  let : IsProbabilityMeasure μ := stoneLaw_prob (coinCharge_probability I)
  let K := binary (EventMeasureAlgebra μ)
  obtain ⟨hp,hn,ho,hd,m,hm,ha,e,ed,_⟩ := fair_coin_example I
  have hμ : metricDensity (EventMeasureAlgebra μ) = #I :=
    (metricDensity_isLeast _).unique hd
  obtain ⟨f⟩ := bit_model μ
  have hmap : metricDensity (MapSpace μ Bool) = #I := by
    simpa only [Cardinal.lift_id,hμ] using metricDensity_homeomorph f.toHomeomorph
  let g := normWeakHomeomorph (rawStoneRestrict (base K) (inclusion K)).continuous.measurable
    (lift_marginal m (inclusion K)) (lift_complete m (inclusion K))
  let w := (e.trans g).trans (weakAmbientHomeomorph _)
  refine ⟨hp,hn,ho,hμ,hmap,m,hm,ha,e,w,ed,fun _ => rfl,?_,?_⟩
  · refine Eq.trans ?_ hmap
    simpa only [Cardinal.lift_id] using (metricDensity_homeomorph e).symm
  · refine Eq.trans ?_ hmap
    simpa only [Cardinal.lift_id] using (metricDensity_homeomorph w).symm

#print axioms reducedProduct_density
#print axioms transfer_rosterDensity
#print axioms StratumModels.density
#print axioms fair_coin_occurrence
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
