import Preservation16410
import SkolemTransfer16410

/-! Corollary 16.4.10, A fixed-cardinal consistency contrast.
Conditional on the named outstanding first-order set-theory results.
The original ConZFC and all four original conclusions are unchanged. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU16410

/-- From any set-sized model of GCH, pass to its countable elementary
hull, meet every dense set, and complete the realized pair. -/
theorem from_GCH_model (V : ZFCModel.{0}) (h : V.GCH) (realize : ExtensionRealization) :
    ∃ (F : GenericFilter (Hull.model V)) (E : GenericPair.{0}) (e : Hull.model V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (e ▸ p)) E.generic) ∧
      E.ground.GCH ∧ E.relationNames ∧ E.Preserves ∧
      E.extension.Equinum (E.extension.power E.extension.omega) E.extension.K := by
  have g := Hull.gch h
  obtain ⟨F⟩ := generic_exists (Hull.small V)
  obtain ⟨E,e,a,r⟩ := realize _ (Hull.small V) g F
  have hg : E.ground.GCH := e ▸ g
  exact ⟨F,E,e,a,hg,r,E.preservation r,E.fixed_continuum r hg⟩

/-- The printed conclusion through the exact published consistency theorem.
This remains a conditional theorem, not a proof from ConZFC alone. -/
theorem fixed_cardinal_contrast_16410
    (constructible : ConZFC → Consistent (fun V => V.GCH))
    (realize : ExtensionRealization)
    (metrics : ∀ V : ZFCModel.{0}, V.GCH → MetricInputs V)
    (central : ∀ V : ZFCModel.{0}, CentralOmission V)
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E) ∧
    Consistent ContinuumOmission ∧
    Independent AbstractAtK ∧
    Independent MetrizableSINAtK :=
  fixed_contrast_from_pairs (Hull.prepare constructible) (pairs_of_realization realize)
    metrics central h

end IU16410
