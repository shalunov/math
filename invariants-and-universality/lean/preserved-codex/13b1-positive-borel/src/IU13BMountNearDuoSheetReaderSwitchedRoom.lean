import IU13BMountNearDuoSheetReaderColumnTarget
import IU13BMountNearDuoSheetReaderRetainRank
import IU13BMountNearDuoSheetReaderPadRoom
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {N : M.obj}
theorem switched_room (issuer : LocalStage M P) (room : StageRoom M δ θ μ V X)
    (next : StageLevel p₀ I₀ E₀ d u R (M.app V μ) N h)
    (encl : Encloses M P M.omega ρ L) (lx : M.mem L P)
    (arrow : RelativeMap M C B Y j i ρ L l t)
    (land : Landed M X P C Y j i ρ K l t L N g) (wi : M.mem M.omega i) :
    StageRoom M δ θ μ V N := by
  have m := next.cut
  have old := initial_stock room.cm (room.cm.1.1.1 _ room.dm _ a₁.inc.2.1) room.lev
  have part := old.toFragment.up m.arrow m.target
  have bd := (bounds_transfer m.arrow old.trans m.target old.nat).mp old.bounds
  have lists := landed_lists room.work part bd issuer.loc.trans issuer.lists encl lx
    arrow land (encl.1.1.1 _ arrow.above _ wi)
  exact stage_room next room.cm room.lev room.above room.dm lists
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

