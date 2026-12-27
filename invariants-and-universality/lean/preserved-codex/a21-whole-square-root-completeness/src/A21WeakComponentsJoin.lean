import A21WeakComponents

/-! Combine the existing continuity and group-root endpoints with the
component certificate on exactly the same fixed interval identification. -/

open Set Filter MeasureTheory Function A21Weak
open IUAppendixA21MeasureSwap
open scoped ENNReal Topology

noncomputable section
namespace ToralAbC

theorem continuous_lift_tower_group_roots_and_components {Z : Type*} [TopologicalSpace Z]
    {R : Z → Lift} (hc : Continuous R)
    (hf : ∀ z, Ergodic (R z).torus area)
    (hg : ∀ z, Ergodic (R z).torus.symm area) :
    ∃ e q, ∃ (he : MeasurePreserving e (law area) intervalVol)
      (hq : MeasurePreserving q intervalVol (law area))
      (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[law area] id),
      let F := fun z => (tagAuto area printedTag (printedFibres (R z).torus.toEquiv)
          (printed_fibres_preserving (R z).law (R z).rlaw)
          (printed_fibres_symm_preserving (R z).law (R z).rlaw)).transported e q he hq heq hqe
      (@Continuous Z (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun z => Quotient.mk _ (F z))) ∧
      (∀ z, (∃ S : AEPair intervalVol, (fun x => S.f (S.f x)) =ᵐ[intervalVol] (F z).f) ↔
        AEConjugate (equivAsAuto (R z).torus.toEquiv)
          (equivAsAuto (R z).torus.toEquiv.symm) area area) ∧
      (∀ z, Nonempty (TwoHalfTowerComponents (equivAsAuto (R z).torus.toEquiv)
        (equivAsAuto (R z).torus.toEquiv.symm) area (F z).f)) := by
  obtain ⟨e,q,he,hq,heq,hqe,cont,root⟩ := continuous_lift_tower_square_iff hc hf hg
  refine ⟨e,q,he,hq,heq,hqe,cont,?_,?_⟩
  · intro z
    exact (aeSquare_iff_automorphism_root _).symm.trans (root z)
  · intro z
    exact transported_towers_exact_components area (R z).torus.toEquiv (hf z) (hg z)
      e q he hq heq hqe

end ToralAbC
