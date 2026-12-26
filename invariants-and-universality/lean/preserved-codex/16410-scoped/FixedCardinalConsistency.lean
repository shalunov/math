import CohenGeneric
import InternalMetric
import InternalOmission

/-!
§16.4.10, “A fixed-cardinal consistency contrast”, lines 3779–3784 of
Boundary-of-Universality.tex at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.

Model-theoretic formulation. Four explicit producer types remain open.
The native modules check the mathematics on the original Lean objects.
-/
set_option autoImplicit false
set_option warningAsError true

namespace IU16410
universe u

def AbstractAtK (M : ZFCModel.{u}) : Prop := UniversalAbstract M M.K
def MetrizableSINAtK (M : ZFCModel.{u}) : Prop := UniversalSIN M M.K

def ContinuumOmission (M : ZFCModel.{u}) : Prop :=
  M.IsAleph M.omegaOne M.K ∧ M.Equinum (M.power M.omega) M.K ∧
  M.Cofinality M.omegaOne M.K ∧ M.mem M.omegaTwo M.K ∧ DiscreteOmission M

/-- A single generic extension witnesses every negative assertion.
Both positive assertions hold in its own ground. -/
structure Contrast (E : CohenExtension.{u}) : Prop where
  preserves : E.Preserves
  groundGCH : E.ground.GCH
  groundAbstract : AbstractAtK E.ground
  groundSIN : MetrizableSINAtK E.ground
  extensionOmission : ContinuumOmission E.extension
  extensionAbstract : ¬ AbstractAtK E.extension
  extensionSIN : ¬ MetrizableSINAtK E.extension

theorem same_models (E : CohenExtension.{u}) (metrics : MetricSources E.ground)
    (negative : NegativeSources E.extension) : Contrast E := by
  have hc := extension_continuum E
  have pos := positive_both metrics E.ground.laws.K_spec.1
    (omega_lt_K E.ground) (E.sequences E.gch)
  have neg := negative_both negative hc
  have cf := negative.limit_cof _ _ ⟨E.extension.laws.omegaOne_spec.1,
    .inr E.extension.laws.omegaOne_spec.2.1⟩ negative.regular E.extension.laws.K_spec
  exact ⟨E.preserve E.ccc, E.gch, pos.1, pos.2,
    ⟨E.extension.laws.K_spec, hc, cf, two_lt_K E.extension, omission_exact negative hc⟩,
    neg.1, neg.2⟩

/-- The full statement conditional on model construction and internal
versions of the cited inputs. The Cohen construction is for every
countable GCH model and its specified generic filter. -/
theorem fixed_cardinal_consistency_contrast
    (prepare : GCHPreparation)
    (force : ForcingConstruction)
    (metrics : ∀ M : ZFCModel.{0}, M.GCH → MetricSources M)
    (negative : ∀ M : ZFCModel.{0}, NegativeSources M)
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E) ∧
    Consistent ContinuumOmission ∧
    Independent AbstractAtK ∧
    Independent MetrizableSINAtK := by
  obtain ⟨E⟩ := make_extension prepare force h
  have report := same_models E (metrics E.ground E.gch) (negative E.extension)
  exact ⟨⟨E, report⟩, ⟨E.extension, report.extensionOmission⟩,
    ⟨⟨E.ground, report.groundAbstract⟩, ⟨E.extension, report.extensionAbstract⟩⟩,
    ⟨⟨E.ground, report.groundSIN⟩, ⟨E.extension, report.extensionSIN⟩⟩⟩

end IU16410

#print IU16410.fixed_cardinal_consistency_contrast
#print axioms IU16410.same_models
#print axioms IU16410.fixed_cardinal_consistency_contrast
