import IU641QBridge
import IU632Witness
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6

theorem fixedQ (ad : AD M) : ∃ J, FixedJ M (Q M) J := by
  have h := InternalJ.chan_meehan_10_7 ad
  rw [sameQ M] at h
  exact transportJ h

end IU641.FO
