import DDNativeSquareReduction
import A21WeakComponentsJoin
open Set Filter MeasureTheory Function A21Weak
open ToralAbC.Symbolic.Branch
noncomputable section
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem actual_square_reduction_and_components (e : Tolerances)
    (hcode : ∀ T : Trees, ∃ S : Set Torus, MeasurableSet S ∧ (∀ᵐ x ∂area, x ∈ S) ∧
      Set.InjOn (torusItinerary T e) S)
    (hpos : ∀ T : Trees, HasBranch T → Nonempty (Paired.Reversal (torusItineraryLaw T e))) :
    ∃ F : Trees → AEPair intervalVol,
      @Continuous Trees (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun T => Quotient.mk _ (F T)) ∧
      (∀ T, Quotient.mk _ (F T) ∈ Set.range (fun q : AeAut intervalVol => aeComp q q)
        ↔ HasBranch T) ∧
      (∀ T, Nonempty (TwoHalfTowerComponents (equivAsAuto (realized e T).torus.toEquiv)
        (equivAsAuto (realized e T).torus.toEquiv.symm) area (F T).f)) := by
  have hf (T : Trees) : Ergodic (realized e T).torus area := by
    obtain ⟨S,hS,hfull,hinj⟩ := hcode T
    exact physical_ergodic_of_conull_injOn T e hS hfull hinj
  have hg (T : Trees) : Ergodic (realized e T).torus.symm area :=
    Ergodic.symm (e := (realized e T).torus.toMeasurableEquiv) (hf T)
  obtain ⟨p,q,hp,hq,hpq,hqp,hcont,hroot,hcomp⟩ :=
    continuous_lift_tower_group_roots_and_components (continuous_realized e) hf hg
  refine ⟨_,hcont,fun T => ?_,hcomp⟩
  obtain ⟨S,hS,hfull,hinj⟩ := hcode T
  exact (quotient_in_square_range _).trans ((hroot T).trans
    (physical_conjugacy_iff_symbolic_branch T e hS hfull hinj (hpos T)))

#print axioms actual_square_reduction_and_components
end ToralAbC.Nested.DualGauge.Native
