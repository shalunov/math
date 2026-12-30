import IU13BMountNearDuoSheetReaderAgreeBelow
import IU13BMountNearDuoSheetReaderPadLand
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

theorem pad_agree (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (room : StageRoom M δ θ μ V X)
    (view : PadView M δ X i β C B (M.app f (M.app W δ)))
    (rd : M.mem ρ δ) (lx : M.mem L X) (yx : M.mem Y X)
    (hit : Diagram M X M.omega C B Y j i ρ L l t)
    (encl : Encloses M X M.omega ρ L)
    (landed : Landed M X X C Y j i ρ (M.app f (M.app W δ)) l t L N g)
    (ar : M.mem a ρ) : AgreeOn M X N a a := by
  have m := now.stage.cut
  have path := now.stage.returns
  have tx := m.target
  have dst := room.work
  have od := ord_mem a₁.inc.1.1 now.book.below
  have wd := od.1 _ now.older _ m.strong.2.1
  have wb := view.ina.1.1 _ view.ib _ wd
  have bx := tx _ (m.arrow.1.2 _ path.dx).1 _ (show M.mem β (M.app f δ) by rw [path.still]; exact view.bd)
  obtain ⟨core,bound,_⟩ := wide_local dst.loc dst.lists bx view.ina wb view.wc
  have span := indexed core view.cx room.cut yx lx hit
  have arrow := relative_map room.cut view.cx yx lx hit
  have cover := room.shelter _ view.bd view.ina _ view.cx view.wc
  have low := wide_selects dst.loc bx view.ina wb view.wc view.ib (cover.2.1 _ view.ib)
  have ord := ord_mem a₁.inc.1.1 rd
  have shelter := room.shelter _ rd encl.1 _ lx encl.2.1
  exact landed.agree_below dst tx (tx _ view.cx) (tx _ view.cx) cover cover bound low arrow
    span (ord.1 _ arrow.above _ wd) yx lx shelter ord ar
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
