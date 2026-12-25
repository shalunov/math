module
public import IU1183Predual
public import IU1183Weak
public import OrdinaryJoin
public import IU1143ChangingTheBaseFullLiftBandSaturation
import all IU1183WeakStar
import all MeasureGeometry
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals ChangingBase1143
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 850000
universe u
variable {Ω : Type u} {A B : ConcreteSetAlgebra Ω}
variable (m : FinitePositiveEventCharge A) (h : A.events ⊆ B.events)

abbrev Extensions := {ρ : FinitePositiveEventCharge B // RawChargeExtends m h ρ}

def liftLaw (x : Extensions m h) : Measure (RawStoneSpace B) := stoneLaw x.1

instance lift_finite (x : Extensions m h) : IsFiniteMeasure (liftLaw m h x) :=
  (rawChargeRadon x.1).1.2

instance lift_regular (x : Extensions m h) : (liftLaw m h x).Regular :=
  (rawChargeRadon x.1).2

theorem lift_marginal (x : Extensions m h) :
    (liftLaw m h x).map (rawStoneRestrict A h) = stoneLaw m :=
  (rawChargeRadon_map_iff m h x.1).mpr x.2

theorem lift_complete :
    GeneratedCompleteLiftFamily (liftLaw m h) (rawStoneRestrict A h) (stoneLaw m) := by
  intro ν hν hgen hm
  have hr := ordinary_finite_regular_of_generated (liftLaw m h) ν hgen
  let c := radonRawCharge (A := B) ⟨⟨ν,hν⟩,hr⟩
  have hc : stoneLaw c = ν := stoneLaw_of_measure ν hν hr
  have he : RawChargeExtends m h c := (rawChargeRadon_map_iff m h c).mp
    ((congrArg (Measure.map (rawStoneRestrict A h)) hc).trans hm)
  exact ⟨⟨c,he⟩,hc⟩

theorem charge_affine_iff (x : Extensions m h) :
    ChargeExtreme m h x.1 ↔ AffineExtremeLift (range (liftLaw m h)) (liftLaw m h x) := by
  constructor
  · intro he
    exact (actualLift_affineExtreme_iff_trace (rawStoneRestrict A h).continuous.measurable
      (lift_marginal m h) (lift_complete m h) x).mpr (stoneLaw_trace he)
  · intro he
    refine ⟨x.2,fun σ τ hσ hτ hmid => ?_⟩
    have hsum : (2 : ℝ≥0∞)⁻¹ • stoneLaw σ + (2 : ℝ≥0∞)⁻¹ • stoneLaw τ = stoneLaw x.1 := by
      rw [← smul_add, stoneLaw_midpoint hmid, smul_add, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    obtain ⟨h₁,h₂⟩ := he _ ⟨⟨σ,hσ⟩,rfl⟩ _ ⟨⟨τ,hτ⟩,rfl⟩ _ _ (by norm_num) (by norm_num)
      ENNReal.inv_two_add_inv_two hsum
    exact ⟨charge_eq_of_stoneLaw_eq h₁, charge_eq_of_stoneLaw_eq h₂⟩

/-- Norm and Banach weak statements for all extensions of the original charge.
The same physical law represents a point in each topology. -/
theorem charge_boundary :
    let P := liftLaw m h
    Nonempty (normBoundary P) ∧ Nonempty (normBoundary P ≃ₜ weakBoundary P) ∧
      ∃ b : RawStoneSpace A → Cardinal.{u},
        PrintedLocalCardinalField (rawStoneRestrict A h) (stoneLaw m)
          (typeZeroRows P (rawStoneRestrict A h)) b ∧
        ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (weakBoundary P ≃ₜ Unit)) ↔
          stoneLaw m {t | 2 ≤ b t} = 0) := by
  have hp := (rawStoneRestrict A h).continuous.measurable
  have hP := lift_marginal m h
  have hc := lift_complete m h
  obtain ⟨ρ,hρ⟩ := chargeExtreme_exists m h
  let x : Extensions m h := ⟨ρ,hρ.1⟩
  let z : normBoundary (liftLaw m h) :=
    ⟨_,x,(charge_affine_iff m h x).mp hρ,rfl⟩
  exact ⟨⟨z⟩,⟨normWeakHomeomorph hp hP hc⟩,boundary_point_iff_typeZero hp hP hc z⟩

/-- Arbitrary generating families. The boundary is formed after taking the
entire fixed-marginal slice of the generated band. -/
theorem band_boundary {S : Type u} {X I : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (G : I → Measure S) [∀ i, IsFiniteMeasure (G i)] {p : S → X} (hp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ] (z : normBoundary (allFullBandLiftLaw G p μ)) :
    let P := allFullBandLiftLaw G p μ
    Nonempty (normBoundary P ≃ₜ weakBoundary P) ∧
      ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
        ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (weakBoundary P ≃ₜ Unit)) ↔
          μ {t | 2 ≤ b t} = 0) := by
  have hP : ∀ i, (allFullBandLiftLaw G p μ i).map p = μ := fun i => i.2
  have hc := allFullBandLiftLaw_complete G p μ
  exact ⟨⟨normWeakHomeomorph hp hP hc⟩,boundary_point_iff_typeZero hp hP hc z⟩

#print axioms charge_affine_iff
#print axioms charge_boundary
#print axioms band_boundary
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
