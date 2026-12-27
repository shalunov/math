import DDNativePhysicalInjection
import DDNativeExactReduction
open ToralAbC Set Filter MeasureTheory Function A21Weak
open ToralAbC.Symbolic.Branch
noncomputable section
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem actual_torus_product_ergodic (T : Trees) (e : Tolerances) :
    Ergodic (Prod.map ((realized e T).torus : Torus → Torus) (realized e T).torus)
      (area.prod area) := by
  obtain ⟨S,hS,hfull,hinj⟩ := actual_itinerary_injective_on_conull T e
  exact physical_product_ergodic_of_conull_injOn T e hS hfull hinj

theorem actual_torus_weak_mixing (T : Trees) (e : Tolerances) :
    Ergodic (Prod.map ((realized e T).torus : Torus → Torus) (realized e T).torus)
      (area.prod area) := actual_torus_product_ergodic T e

theorem analytic_complete_interval_squares_of_positive (e : Tolerances)
    (hpos : ∀ T : Trees, HasBranch T → Nonempty (Paired.Reversal (torusItineraryLaw T e))) :
    let μ := intervalVol
    let S : Set (AeAut μ) := Set.range (fun q : AeAut μ => aeComp q q)
    @PolishSpace (AeAut μ) (weakTopology μ) ∧
    @AnalyticSet (AeAut μ) (weakTopology μ) S ∧
    ∀ (A : Set IU.A21.Baire), AnalyticSet A →
      ∃ F : IU.A21.Baire → AeAut μ,
        @Continuous IU.A21.Baire (AeAut μ) inferInstance (weakTopology μ) F ∧ F ⁻¹' S = A :=
  analytic_complete_interval_squares_of_actual_coding e
    (fun T => actual_itinerary_injective_on_conull T e) hpos

theorem actual_torus_inverse_weak_mixing (T : Trees) (e : Tolerances) :
    Ergodic (Prod.map ((realized e T).torus.symm : Torus → Torus) (realized e T).torus.symm)
      (area.prod area) := by
  let a := (realized e T).torus.toMeasurableEquiv
  exact Ergodic.symm (e := a.prodCongr a) (actual_torus_weak_mixing T e)

theorem actual_same_family_analytic_hardness_and_components (e : Tolerances)
    (hpos : ∀ T : Trees, HasBranch T → Nonempty (Paired.Reversal (torusItineraryLaw T e))) :
    ∃ F : Trees → AEPair intervalVol,
      @Continuous Trees (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun T => Quotient.mk _ (F T)) ∧
      (∀ T, Quotient.mk _ (F T) ∈ Set.range (fun q : AeAut intervalVol => aeComp q q)
        ↔ HasBranch T) ∧
      (∀ T, Nonempty (TwoHalfTowerComponents (equivAsAuto (realized e T).torus.toEquiv)
        (equivAsAuto (realized e T).torus.toEquiv.symm) area (F T).f)) ∧
      ∀ A : Set IU.A21.Baire, AnalyticSet A →
        ∃ G : IU.A21.Baire → Trees, Continuous G ∧
          (fun y => Quotient.mk _ (F (G y))) ⁻¹'
            Set.range (fun q : AeAut intervalVol => aeComp q q) = A := by
  obtain ⟨F,hF,hroot,hcomp⟩ := actual_square_reduction_and_components e
    (fun T => actual_itinerary_injective_on_conull T e) hpos
  refine ⟨F,hF,hroot,hcomp,fun A hA => ?_⟩
  obtain ⟨G,hG,hbr⟩ := branch_hard_on_exact_trees A hA
  exact ⟨G,hG,Set.ext fun y => (hroot (G y)).trans (hbr y)⟩

#print axioms actual_torus_inverse_weak_mixing
#print axioms actual_same_family_analytic_hardness_and_components
#print axioms actual_torus_weak_mixing
#print axioms analytic_complete_interval_squares_of_positive
end ToralAbC.Nested.DualGauge.Native
