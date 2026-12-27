import FixedResult16410
import CohenConcreteExtension16410
import InternalDouchaTopology16410
import CentralOmission16410

/-! Assembly at the original §16.4.10 interfaces. The two open inputs
are explicit in the last theorem. The negative model needs neither
metric universality nor a transitivity assumption. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16410
open CohenRealization

theorem negative_for_specified_filter (V : ZFCModel.{0}) (cnt : CountableModel V)
    (g : V.GCH) (F : GenericFilter V) :
    ∃ (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames ∧ E.Preserves ∧ ContinuumOmission E.extension ∧
      ¬ AbstractAtK E.extension ∧ ¬ MetrizableSINAtK E.extension := by
  obtain ⟨E,eq,h,r,pr,c⟩ := concrete_same_filter_preserved_continuum V cnt g F
  have hg : E.ground.GCH := eq ▸ g
  exact ⟨E.cohen r hg,eq,h,r,pr,internal_omission_and_negatives E.extension c⟩

theorem negative_consistency_of_gch (h : Consistent (fun V => V.GCH)) :
    Consistent (fun M => ContinuumOmission M ∧ ¬AbstractAtK M ∧ ¬MetrizableSINAtK M) := by
  obtain ⟨V,g⟩ := h
  obtain ⟨F⟩ := generic_exists (Hull.small V)
  obtain ⟨E,_,_,_,_,neg⟩ :=
    negative_for_specified_filter (Hull.model V) (Hull.small V) (Hull.gch g) F
  exact ⟨E.extension,neg⟩

/-- The original full receiver. No forcing, metrization, preservation
or omission argument remains. This is a conditional statement. -/
theorem realized_contrast_16410
    (constructible : ConZFC → Consistent (fun V => V.GCH))
    (doucha : ∀ M : ZFCModel.{0}, M.GCH →
      ∀ k, M.InfiniteCard k → M.mem M.omega k →
        ∃ H : GroupCode M, ∃ t e, BiMetric H t e ∧ WeightEq H t k ∧
          ∀ G : GroupCode M, ∀ s d, BiMetric G s d → WeightLE G s k →
            ∃ f, Hom G H f ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
              ∀ q : Radius M, q.small d x y ↔ q.small e (M.app f x) (M.app f y))
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E) ∧ Consistent ContinuumOmission ∧
      Independent AbstractAtK ∧ Independent MetrizableSINAtK :=
  fixed_cardinal_contrast_16410 constructible concrete_extension_realization
    (fun M g => ⟨SINMetric.original_sin_metrization,doucha M g⟩) internal_central_omission h

end IU16410
