import IU222ActualRelativeBind
import IU222SharedOpenCut

open IU16410 IU823FO IU821FO
open IU222FO.SharedOpenCut

noncomputable section
namespace IU222FO.ActualRelative
universe u
variable {M : Model.{u}}

theorem open_parameter_eval (p : Real M) (j : N (inner p)) (r : Real (inner p)) :
    OpenAt p ((compare p).nat j) ((compare p).real r) ↔ OpenAt (innerReal p) j r := by
  simpa only [compare_parameter] using old_open_eval (compare p) (innerReal p) r j

theorem open_parameter_charge (p : Real M) (j n : N (inner p)) :
    charge p ((compare p).nat j) ((compare p).nat n) =
      (compare p).nat (charge (innerReal p) j n) := by
  simpa only [compare_parameter] using open_charge_eq (compare p) (innerReal p) j n

theorem open_parameter_code (p : Real M) (j : N (inner p)) :
    ∃ Q : Real (inner p), (∀ k b, Mark Q k b ↔ IU222FO.SharedOpenCut.Below (innerReal p) j k b) ∧
      ∀ k b, Mark ((compare p).real Q) k b ↔ IU222FO.SharedOpenCut.Below p ((compare p).nat j) k b := by
  simpa only [compare_parameter] using shared_open_code (compare p) (innerReal p) j

theorem open_parameter_small (p : Real M) : Small p ↔ Small (innerReal p) := by
  simpa only [compare_parameter] using small_iff_between (compare p) (innerReal p)

end IU222FO.ActualRelative
