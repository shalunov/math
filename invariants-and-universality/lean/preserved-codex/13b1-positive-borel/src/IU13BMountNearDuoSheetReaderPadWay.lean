import IU13BMountNearDuoSheetReaderPadRoom
import IU13BMountNearDuoSheetReaderPadPair
import IU13BMountNearDuoSheetReaderBuildPassage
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
theorem pad_way (rank : AllRanks e₁ J E₀)
    (now : Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i)
    (room : StageRoom M δ θ μ V X)
    (rd : M.mem ρ δ) (lx : M.mem L X) (encl : Encloses M X M.omega ρ L)
    (arrow : RelativeMap M C B Y j i ρ L l t)
    (land : Landed M X X C Y j i ρ (M.app f (M.app W δ)) l t L N g) :
    ∃ h, Passage p₀ I₀ E₀ d u R (M.app V μ) X N f h g h₀ r₁ i ∧
      Returns e₁ d u R (M.app V μ) N h (M.app W d) ∧ StageRoom M δ θ μ V N := by
  have oi := ord_mem a₁.inc.1.1 now.book.below
  obtain ⟨h,m,comp⟩ := join_cut now.stage.cut room.cm room.lev room.dm now.older oi
    land.arrow land.trans land.fixed
  obtain ⟨way,path⟩ := build_passage rank now.toSitting m comp now.stage.small rd arrow land
  exact ⟨h,way,path,landed_room room way.next encl lx arrow land
    (oi.1 _ now.older _ now.stage.cut.strong.2.1)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
