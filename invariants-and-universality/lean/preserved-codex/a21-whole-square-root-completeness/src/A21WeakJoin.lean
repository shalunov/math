import A21WeakRelabel

open Set Filter MeasureTheory Function A21Weak
open IUAppendixA21TowerAlgebra IUAppendixA21TowerMeasure IUAppendixA21MeasureSwap
open scoped ENNReal Topology
noncomputable section
namespace ToralAbC

theorem continuous_lift_tower_square_iff {Z : Type*} [TopologicalSpace Z]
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
      ∀ z, AESquare intervalVol (F z).f ↔
        AEConjugate (equivAsAuto (R z).torus.toEquiv) (equivAsAuto (R z).torus.toEquiv.symm) area area := by
  obtain ⟨e,q,he,hq,heq,hqe,hcont⟩ := continuous_lift_tower_lebesgue hc
  refine ⟨e,q,he,hq,heq,hqe,hcont,fun z => ?_⟩
  let T := (R z).torus.toEquiv
  have hT : MeasurePreserving T area area := (R z).law
  have hI : MeasurePreserving T.symm area area := (R z).rlaw
  have hh := preserves_skew area printedTag (printed_fibres_preserving hT hI)
  exact (aeSquare_transport hh he hq heq hqe).trans
    ((relabel_rootable area T hT hI).trans
      (IUAppendixA21MeasureReturn.doubled_tower_ae_square_iff_base_conjugate
        (equivAsAuto T) (equivAsAuto T.symm) area area (hf z) (hg z) hI.measurable))

end ToralAbC

