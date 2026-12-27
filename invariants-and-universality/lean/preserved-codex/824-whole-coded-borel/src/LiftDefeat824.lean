import LiftDefeatCode824
import LiftDefeatZero824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M N : Sets.{u}} (h : ZF M)
variable {W E p u F G k l : M.obj} {F' G' : N.obj}

/-- A total coded refutation on a condition transfers to every parameter
in that condition in a larger model. The two readers may have new domains. -/
theorem lift_defeat (j : Inner M N)
    (w : Approx.works M W) (_t : Game.turns M E) (cp : code M p) (cu : code M u)
    (rf : represented M k F) (rg : represented M l G)
    (rf' : represented N (j.i k) F') (rg' : represented N (j.i l) G') (side : Bool)
    (d : ∀ r, real M r → event M u r →
      Game.defeat j.inside W E p u (M.app G r) r (M.app F r) side) :
    ∀ r, real N r → event N (j.i u) r →
      Game.defeat j.outside (j.i W) (j.i E) (j.i p) (j.i u) (N.app G' r) r (N.app F' r) side := by
  obtain ⟨q,cq,b⟩ := LiftPlay.defeat_code j.inside w E cp cu rf.2.1 rg.2.1 side
  have a : ∀ r, real M r → event M q r :=
    fun r rr => (b (same j.inside) rf rg r rr).mpr (d r rr)
  exact fun r rr => (b j rf' rg' r rr).mp (LiftPlay.event_universal j cq a r rr)

end Brief824.Degree
