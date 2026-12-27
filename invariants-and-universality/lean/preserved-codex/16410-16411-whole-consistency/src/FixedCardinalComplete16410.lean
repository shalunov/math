import GuestExtension16410
import ConstructibleGCH16410
import RealizedContrast16410

/-! Boundary of Universality §16.4.10, manuscript lines 3779–3784. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16410

theorem fixed_cardinal_consistency_16410 (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E) ∧ Consistent ContinuumOmission ∧
      Independent AbstractAtK ∧ Independent MetrizableSINAtK :=
  realized_contrast_16410 conZFC_to_consistent_gch
    (fun M g => (DouchaMixed.metric_inputs M g).isometricHost) h

end IU16410
