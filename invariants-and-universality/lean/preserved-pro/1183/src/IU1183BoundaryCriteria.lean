module
public import IU1183MapAR
public import IU1183BoundaryDensity
public import IU1183Normalize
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
open RelativeFairOrdinals ChangingBase1143 EventMeasureAlgebra
open scoped SignedVariation
set_option maxHeartbeats 1400000

universe w u v
variable {X : Type v} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {b : X → Cardinal.{u}}

/-- Apply the countable product argument directly to the measurable-map
spaces. This keeps the original bases and allows different stratum weights. -/
theorem reducedProduct_criteria (hc : Countable (Varying μ b)) (hn : Nonempty (Varying μ b))
    (hs : ∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) :
    HilbertCriteria.{w} (ReducedProduct μ b) := by
  let Y (i : Varying μ b) := MapSpace (μ.restrict {x | b x = i.1.1}) i.1.1.ord.ToType
  refine product_criteria Y ?_
  intro i
  obtain ⟨hp,ha,h₂,he⟩ := hs i
  let : Nontrivial i.1.1.ord.ToType := ⟨Cardinal.two_le_iff.mp (h₂.trans_eq he.symm)⟩
  exact mapSpace_criteria _ ha hp _

variable {S : Type u} {Y : Type*} [MeasurableSpace S] {P : Y → Measure S}
  [∀ i,IsFiniteMeasure (P i)] {p : S → X}

/-- The same type-zero field describes the point case, the countable product,
the common density and the two topologies on the physical extreme laws. -/
def BoundaryCriteria (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] (p : S → X)
    (μ : Measure X) [IsFiniteMeasure μ] : Prop :=
  ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
    Countable (Varying μ b) ∧
    (∀ i : Varying μ b, let ν := μ.restrict {x | b x = i.1.1}
      0 < ν univ ∧ Splittable ν ∧ 2 ≤ i.1.1 ∧ #i.1.1.ord.ToType = i.1.1) ∧
    (∃ e : ReducedProduct μ b ≃ₜ normBoundary P,
      ∃ f : ReducedProduct μ b ≃ₜ ambientWeakBoundary P,
        ∀ r, (f r).1 = toWeakSpace ℝ (SignedMeasure S) (e r).1.1) ∧
    (IsEmpty (Varying μ b) ↔ μ {x | 2 ≤ b x} = 0) ∧
    ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ↔
      μ {x | 2 ≤ b x} = 0) ∧
    (Nonempty (Varying μ b) →
      ℵ₀ ≤ rosterDensity μ b ∧
      metricDensity (ReducedProduct μ b) = Cardinal.lift.{u+1} (rosterDensity μ b) ∧
      Cardinal.lift.{v} (metricDensity (normBoundary P)) = rosterDensity μ b ∧
      Cardinal.lift.{v} (metricDensity (ambientWeakBoundary P)) = rosterDensity μ b ∧
      HilbertCriteria.{w} (ReducedProduct μ b) ∧
      HilbertCriteria.{w} (normBoundary P) ∧ HilbertCriteria.{w} (ambientWeakBoundary P))

theorem StratumModels.criteria (h : StratumModels P p μ) : BoundaryCriteria.{w} P p μ := by
  obtain ⟨b,hb,hc,hs,⟨e,f,hf⟩,he,hp⟩ := h
  refine ⟨b,hb,hc,hs,⟨e,f,hf⟩,he,hp,fun hn => ?_⟩
  obtain ⟨hi,hd⟩ := reducedProduct_density hc hn hs
  have c := reducedProduct_criteria.{w} hc hn hs
  exact ⟨hi,hd,transfer_rosterDensity hd e,transfer_rosterDensity hd f,
    c,c.of_homeomorph e,c.of_homeomorph f⟩

/-- The identity on signed laws is the homeomorphism in both branches.
The second branch supplies noncompactness, complete metrizability, the
extension property and the countable self-power for each boundary. -/
theorem BoundaryCriteria.alternative (h : BoundaryCriteria.{w} P p μ) :
    (∃ e : normBoundary P ≃ₜ ambientWeakBoundary P,
      ∀ z, (e z).1 = toWeakSpace ℝ (SignedMeasure S) z.1.1) ∧
    ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (ambientWeakBoundary P ≃ₜ Unit)) ∨
      (HilbertCriteria.{w} (normBoundary P) ∧ HilbertCriteria.{w} (ambientWeakBoundary P) ∧
       ℵ₀ ≤ metricDensity (normBoundary P) ∧
       metricDensity (normBoundary P) = metricDensity (ambientWeakBoundary P))) := by
  obtain ⟨b,_,_,_,⟨e,f,hf⟩,he,hp,hd⟩ := h
  refine ⟨⟨e.symm.trans f,fun z => ?_⟩,?_⟩
  · change (f (e.symm z)).1 = _
    rw [hf,e.apply_symm_apply]
  · rcases isEmpty_or_nonempty (Varying μ b) with h0 | hn
    · exact Or.inl (hp.mpr (he.mp h0))
    obtain ⟨hi,_,en,ew,_,cn,cw⟩ := hd hn
    exact Or.inr ⟨cn,cw,Cardinal.aleph0_le_lift.mp (hi.trans_eq en.symm),
      Cardinal.lift_inj.mp (en.trans ew.symm)⟩

theorem band_criteria {I : Type*} (G : I → Measure S) [∀ i, IsFiniteMeasure (G i)]
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (allFullBandLiftLaw G p μ)) :
    BoundaryCriteria.{w} (allFullBandLiftLaw G p μ) p μ :=
  (atomless_band G hp ha z).criteria

theorem ideal_criteria {H : Submodule ℝ (SignedMeasure S)} (h : BandOnPositive H)
    (hp : Measurable p) (ha : Splittable μ) (z : normBoundary (idealLaw H p μ)) :
    BoundaryCriteria.{w} (idealLaw H p μ) p μ :=
  (atomless_ideal h hp ha z).criteria

#check reducedProduct_criteria
#check BoundaryCriteria
#check BoundaryCriteria.alternative
#print axioms reducedProduct_criteria
#print axioms StratumModels.criteria
#print axioms BoundaryCriteria.alternative
#print axioms band_criteria
#print axioms ideal_criteria
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
