import GroundTransitiveCover16410
import CohenConcreteCardinals16410
import Preservation16410

/-! The actual published ExtensionRealization boundary is now inhabited.
There is no transitive-cover, cardinal-preservation, ordinary relation
name, or full-ZFC assumption on the specific quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization

/-- The original countable GCH ground and the supplied generic are kept
literally. In fact the same-carrier construction does not use GCH or
external countability once that genuine ordinary filter is supplied. -/
theorem concrete_extension_realization : ExtensionRealization := by
  intro V _ _ F
  exact concrete_extension_from_cover (ground_transitive_cover V) F

theorem concrete_generated_pairs : GeneratedPairs :=
  pairs_of_realization concrete_extension_realization

theorem concrete_forcing_construction : ForcingConstruction :=
  forcing_of_realization concrete_extension_realization

/-- The actual original pair, preserving all the named cardinal and
cofinality data, has the printed continuum in the forced model. -/
theorem concrete_same_filter_preserved_continuum
    (V : ZFCModel.{0}) (cnt : CountableModel V) (gch : V.GCH) (F : GenericFilter V) :
    ∃ (E : GenericPair.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames ∧ E.Preserves ∧
      E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K := by
  obtain ⟨E,e,hit,raw⟩ := concrete_extension_realization V cnt gch F
  have hg : E.ground.GCH := e ▸ gch
  exact ⟨E,e,hit,raw,E.preservation raw,E.fixed_continuum raw hg⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.concrete_extension_realization
#print axioms IU16410.CohenRealization.concrete_generated_pairs
#print axioms IU16410.CohenRealization.concrete_forcing_construction
#print axioms IU16410.CohenRealization.concrete_same_filter_preserved_continuum
