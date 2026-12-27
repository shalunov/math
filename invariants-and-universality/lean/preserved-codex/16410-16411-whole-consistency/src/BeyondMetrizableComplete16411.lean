import FixedCardinalComplete16410
import ConcreteCorollary16411

/-! Boundary of Universality §16.4.11, manuscript lines 3786–3791.
All the model conclusions below use the original internal carrier and
the same shared isometric host supplier as §16.4.10. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
universe u
namespace IU16411
open IU16410 IU.FixedGroupHosts InvariantsUniversality.OmittedGroup.Metric
open scoped Cardinal Ordinal

theorem joint_filter_contrast (V : ZFCModel.{0}) (cnt : CountableModel V) (g : V.GCH)
    (F : GenericFilter V) :
    ∃ (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames ∧ E.Preserves ∧
      E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K ∧
      Contrast E ∧ UniversalPower E.ground ∧ CentralTest E.extension ∧
      AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension ∧ Independent AllSINAtK := by
  obtain ⟨E,eq,h,r,p,c,_,_,k⟩ := same_filter V cnt g F
  exact ⟨E,eq,h,r,p,c,k (DouchaMixed.metric_inputs _ E.gch) (internal_central_omission _)⟩

theorem joint_consistency_contrast (h : ConZFC) :
    ∃ (V : ZFCModel.{0}) (_ : CountableModel V) (_ : V.GCH) (F : GenericFilter V)
        (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames ∧ E.Preserves ∧
      E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K ∧
      Contrast E ∧ UniversalPower E.ground ∧ CentralTest E.extension ∧
      AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension ∧ Independent AllSINAtK := by
  obtain ⟨V,cnt,g⟩ := Hull.prepare conZFC_to_consistent_gch (Classical.choice h)
  obtain ⟨F⟩ := generic_exists cnt
  exact ⟨V,cnt,g,F,joint_filter_contrast V cnt g F⟩

theorem beyond_metrizable_complete_16411 :
    (∀ {δ K : Cardinal.{u}}, ℵ₀ ≤ δ → K = 2 ^ δ → K.IsSingular →
      ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
        [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)], #I ≤ K →
        (∀ i, WeightAtMost (H i) K) → (∀ i, ResiduallyMetrizable (H i)) →
        CommonDiscreteGuest H (Order.succ K.ord.cof)) ∧
    ((Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1) →
      ¬ HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    (GCH.{u} → HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
      HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    (ConZFC → (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
        Independent AllSINAtK) :=
  ⟨beyond_metrizable_concrete_conditional.1, beyond_metrizable_concrete_conditional.2.1,
    beyond_metrizable_concrete_conditional.2.2.1,
    concrete_comparison conZFC_to_consistent_gch DouchaMixed.metric_inputs internal_central_omission⟩

end IU16411
