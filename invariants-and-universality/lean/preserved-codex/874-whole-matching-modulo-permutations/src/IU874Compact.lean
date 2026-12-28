import CompactModel224
import IU874FiniteAction
import IU874FiniteCover
open IU16410 IU823FO
open IU222FO (FiniteIn CountableIn)
open Classical
namespace IU874Finite
universe u
variable {M : Model.{u}} {I J H B W : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

/-- On a finite group the internal subcover result works for every cover.
    In particular it works for the relatively open covers defining CompactOn. -/
theorem compact_of_finite_group (fin : FiniteIn M H) (J : M.obj) :
    Joined224.CompactOn M J H := by
  intro B W _open cov
  exact finite_subcover fin cov

theorem compact_of_finite_positions (fin : FiniteIn M J) (act : IU224.Action M J H) :
    Joined224.CompactOn M J H :=
  compact_of_finite_group (finite_action fin act) J

end IU874Finite
