import A21WeakGroupRoot
import DGRealization

open Set Filter MeasureTheory Function A21Weak
open IUAppendixA21TowerAlgebra IUAppendixA21TowerMeasure IUAppendixA21MeasureSwap
open scoped ENNReal Topology
noncomputable section
namespace ToralAbC.Nested.DualGauge

/-- The checked downstream construction, applied to the exact V10 toral family,
not the earlier public variable family. The two ergodicity inputs must be
discharged for this same realization. -/
theorem realized_lebesgue_square_iff (eTol : Tolerances)
    (hf : ∀ T : Trees, Ergodic (realized eTol T).torus area)
    (hg : ∀ T : Trees, Ergodic (realized eTol T).torus.symm area) :
    ∃ e q, ∃ (he : MeasurePreserving e (law area) intervalVol)
      (hq : MeasurePreserving q intervalVol (law area))
      (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[law area] id),
      let F := fun T : Trees =>
        let R := realized eTol T
        (tagAuto area printedTag (printedFibres R.torus.toEquiv)
          (printed_fibres_preserving R.law R.rlaw)
          (printed_fibres_symm_preserving R.law R.rlaw)).transported e q he hq heq hqe
      (@Continuous Trees (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun T => Quotient.mk _ (F T))) ∧
      ∀ T : Trees, (∃ S : AEPair intervalVol, (fun x => S.f (S.f x)) =ᵐ[intervalVol] (F T).f) ↔
        AEConjugate (equivAsAuto (realized eTol T).torus.toEquiv)
          (equivAsAuto (realized eTol T).torus.toEquiv.symm) area area := by
  obtain ⟨e,q,he,hq,heq,hqe,hcont,hroot⟩ :=
    continuous_lift_tower_square_iff (continuous_realized eTol) hf hg
  exact ⟨e,q,he,hq,heq,hqe,hcont,fun T => (aeSquare_iff_automorphism_root _).symm.trans (hroot T)⟩

end ToralAbC.Nested.DualGauge

