import CERoster321
import IU311InternalOrdinalOwner
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

/-- Exact same-model receiver of the published ordinal component. -/
theorem of_owner (h : IU311Internal.OrdinalOnly.{u}) (M : Model.{u}) (ad : AD M) :
    OrdinalProjection M := ordinal_adapter (h M ad)
end CE321.Bridge

namespace CE321
universe u

/-- The common-copy projection in every membership model of ZF+AD. -/
theorem ordinal_projection_311 (M : Model.{u}) (ad : AD M) : OrdinalProjection M :=
  Bridge.of_owner IU311Internal.native_ordinal_owner M ad

/-- Theorem 3.2.1, arbitrary-model ZF+AD reading. The same injection and
lift serve all tagged arities, forward classification, converse and recovery. -/
theorem eqcanon_internal (M : Model.{u}) (ad : AD M) : Conclusion M :=
  eqcanon_internal_of_ordinal_projection M (ordinal_projection_311 M) ad

end CE321
