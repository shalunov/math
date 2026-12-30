import B2IndexedSupply
import SharpActualEMSilver
import SharpActualEMValidator
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

noncomputable def sharpEMTheta : SilverLanguage.Formula (Fin 2) :=
  sharpEMSilver sharpEMValidator

theorem sharp_actual_em_theta_at (V : ZFCModel.{0}) (x y : V.obj) :
    silverAt V sharpEMTheta x y ↔ sharpEMValidation V x y :=
  (sharp_actual_em_silver_at V sharpEMValidator x y).trans (sharp_actual_em_validation V x y)

theorem sharp_actual_em_theta_ground (V : ZFCModel.{0}) : witnessesToTails V sharpEMTheta :=
  (sharp_actual_em_silver_ground V sharpEMValidator).mpr (sharp_actual_em_witnesses_to_tails V)

/-- Readback of the outstanding obligation for the very same theta. -/
theorem sharp_actual_em_theta_marked_iff (V : ZFCModel.{0}) :
    validateMarked V sharpEMTheta ↔
      ∀ x α X R β f B T u J, Marked V α X R β f B T u x →
        sharpLiteralConstructible V B x →
        forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β →
        ∃ y, sharpEMValidation V x y := by
  unfold validateMarked
  simp only [sharp_actual_em_theta_at]
end IU13B2.Dyadic.InternalTree.Loom
