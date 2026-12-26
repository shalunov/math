import CofinalityTransfer16410

/-! Preservation is a consequence of ordinary relation names and
the generated-pair axioms. No preservation premise remains. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u

namespace GenericPair
variable (E : GenericPair.{u}) (raw : E.relationNames)
include raw

theorem cof_iff (a k) (hk : E.ground.Ordinal k) :
    E.ground.Cofinality a k ↔
      E.extension.Cofinality (E.includeGround a) (E.includeGround k) := by
  constructor
  · rintro ⟨ha,h,least⟩
    refine ⟨(E.preserves_cards raw _).mp ha,E.lift_cofinal h,?_⟩
    intro x hx c
    obtain ⟨b,hb,rfl⟩ := (E.membership _ _).mp hx
    exact least _ hb (E.reflect_cofinal raw (ord_mem ha.1 hb) hk c)
  · rintro ⟨h,c,least⟩
    have ha := (E.preserves_cards raw _).mpr h
    exact ⟨ha,E.reflect_cofinal raw ha.1 hk c,
      fun _ u f => least _ ((E.lift_mem _ _).mpr u) (E.lift_cofinal f)⟩

theorem preservation : E.Preserves :=
  E.preserve_of_invariants (E.preserves_cards raw) (E.old_ordinal (E.preserves_cards raw))
    (E.cof_iff raw)

def cohen (g : E.ground.GCH) : CohenExtension.{u} :=
  E.complete g (E.preservation raw) raw

theorem fixed_continuum (g : E.ground.GCH) :
    E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K :=
  extension_continuum (E.cohen raw g)

end GenericPair

/-- The residual forcing-theorem join. There is no ccc, cardinal comparison,
continuum, or preservation assumption. The filter is the specified one. -/
def ExtensionRealization : Prop :=
  ∀ (V : ZFCModel.{0}), CountableModel V → V.GCH → ∀ F : GenericFilter V,
    ∃ (E : GenericPair.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames

theorem pairs_of_realization (h : ExtensionRealization) : GeneratedPairs := by
  intro V cnt gch F
  obtain ⟨E,e,hit,r⟩ := h V cnt gch F
  exact ⟨E,e,hit,E.preservation r,r⟩

theorem forcing_of_realization (h : ExtensionRealization) : ForcingConstruction :=
  forcing_of_pairs (pairs_of_realization h)

/-- One object for the positive and negative models, without a separate
preservation hypothesis. -/
theorem contrast_of_relation_names (E : GenericPair.{u}) (g : E.ground.GCH)
    (r : E.relationNames) (m : MetricInputs E.ground) (c : CentralOmission E.extension) :
    Contrast (E.cohen r g) :=
  contrast_for_pair E g (E.preservation r) r m c

end IU16410
