import DDNativeActualA21
import DGNativeBranchReversal

noncomputable section
open Set Filter MeasureTheory Function A21Weak ToralAbC
open ToralAbC.Symbolic ToralAbC.Symbolic.Branch ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift ToralAbC.Nested.DualGauge
open scoped Topology ContDiff

namespace InvariantsUniversality.AppendixA21

local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

/-- Exact weak-topology range of the squaring operation on Lebesgue-space
automorphisms, with quotienting by equality almost everywhere. -/
def Squares : Set (AeAut intervalVol) := Set.range (fun q : AeAut intervalVol => aeComp q q)

def Base (T : Trees) : Lift := realized geometric T

/-- The continuous smooth area-preserving torus base family and its inverse
are genuinely weakly mixing. -/
theorem smooth_weakly_mixing_bases :
    Continuous Base ∧
    ∀ T, ContDiff ℝ ∞ (Base T).up ∧ ContDiff ℝ ∞ (Base T).rev ∧
      LeftInverse (Base T).rev (Base T).up ∧ LeftInverse (Base T).up (Base T).rev ∧
      MeasurePreserving (Base T).torus area area ∧ MeasurePreserving (Base T).torus.symm area area ∧
      Ergodic (Prod.map ((Base T).torus : Torus → Torus) (Base T).torus) (area.prod area) ∧
      Ergodic (Prod.map ((Base T).torus.symm : Torus → Torus) (Base T).torus.symm) (area.prod area) := by
  refine ⟨continuous_realized geometric, fun T => ⟨(Base T).smooth, (Base T).rsmooth,
    (Base T).left, (Base T).right, (Base T).law, (Base T).rlaw, ?_, ?_⟩⟩
  · exact Native.actual_torus_weak_mixing T geometric
  · exact Native.actual_torus_inverse_weak_mixing T geometric

/-- Appendix A.2.1. One exact family of interval automorphisms, continuous
for the weak topology, carries the two prescribed half-mass ergodic
tower components; squaring in the full automorphism group detects an
infinite branch. On this same family every analytic Baire set reduces
continuously to the square locus. That locus is analytic in the
actual Polish weak topology. -/
theorem printed_A21 :
    @PolishSpace (AeAut intervalVol) (weakTopology intervalVol) ∧
    @AnalyticSet (AeAut intervalVol) (weakTopology intervalVol) Squares ∧
    (∀ T, Ergodic (Prod.map ((Base T).torus : Torus → Torus) (Base T).torus) (area.prod area) ∧
      Ergodic (Prod.map ((Base T).torus.symm : Torus → Torus) (Base T).torus.symm) (area.prod area)) ∧
    ∃ F : Trees → AEPair intervalVol,
      @Continuous Trees (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun T => Quotient.mk _ (F T)) ∧
      (∀ T, Quotient.mk _ (F T) ∈ Squares ↔ HasBranch T) ∧
      (∀ T, Nonempty (TwoHalfTowerComponents (equivAsAuto (Base T).torus.toEquiv)
        (equivAsAuto (Base T).torus.toEquiv.symm) area (F T).f)) ∧
      ∀ A : Set IU.A21.Baire, AnalyticSet A →
        ∃ G : IU.A21.Baire → Trees, Continuous G ∧
          (fun y => Quotient.mk _ (F (G y))) ⁻¹' Squares = A := by
  refine ⟨interval_weak_polish,analytic_interval_quotient_squares,fun T =>
    ⟨Native.actual_torus_weak_mixing T geometric,Native.actual_torus_inverse_weak_mixing T geometric⟩,?_⟩
  exact Native.actual_same_family_analytic_hardness_and_components geometric
    (fun T => Paired.Native.branch_reversal_torus_itinerary T geometric)

/-- The literal square locus is complete analytic. -/
theorem square_locus_complete_analytic :
    @PolishSpace (AeAut intervalVol) (weakTopology intervalVol) ∧
    @AnalyticSet (AeAut intervalVol) (weakTopology intervalVol) Squares ∧
    ∀ (A : Set IU.A21.Baire), AnalyticSet A →
      ∃ F : IU.A21.Baire → AeAut intervalVol,
        @Continuous IU.A21.Baire (AeAut intervalVol) inferInstance (weakTopology intervalVol) F ∧
        F ⁻¹' Squares = A :=
  Native.analytic_complete_interval_squares_of_positive geometric
    (fun T => Paired.Native.branch_reversal_torus_itinerary T geometric)

#print axioms smooth_weakly_mixing_bases
#print axioms printed_A21
#print axioms square_locus_complete_analytic
end InvariantsUniversality.AppendixA21
