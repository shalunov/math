import IU13BMountNearDuoSheetReaderPadView
import IU13BMountNearDuoSheetReaderIssueClosed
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

theorem pad_land (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (room : StageRoom M δ θ μ V X)
    (view : PadView M δ X i β C B (M.app f (M.app W δ)))
    (rd : M.mem ρ δ) (lx : M.mem L X) (yx : M.mem Y X) (jx : M.mem j X)
    (lc : M.mem l C) (tc : M.mem t C)
    (hit : Diagram M X M.omega C B Y j i ρ L l t) :
    RelativeMap M C B Y j i ρ L l t ∧
    ∃ N g, Landed M X X C Y j i ρ (M.app f (M.app W δ)) l t L N g := by
  have m := now.stage.cut
  have path := now.stage.returns
  have tx := m.target
  have dst := room.work
  have od := ord_mem a₁.inc.1.1 now.book.below
  have wd := od.1 _ now.older _ m.strong.2.1
  have wb := view.ina.1.1 _ view.ib _ wd
  have bx := tx _ (m.arrow.1.2 _ path.dx).1 _ (show M.mem β (M.app f δ) by rw [path.still]; exact view.bd)
  obtain ⟨core,bound,closed⟩ := wide_local dst.loc dst.lists bx view.ina wb view.wc
  have span := indexed core view.cx room.cut yx lx hit
  have arrow := relative_map room.cut view.cx yx lx hit
  have cover := room.shelter _ view.bd view.ina _ view.cx view.wc
  obtain ⟨sect,sq,ds,_⟩ := path.regions
  have tables := issuer_tables tx tx view.cx view.cx cover view.ib view.ck (ds _ rd)
    yx jx arrow.elem.1 view.inside sect sq
  have kp := tx _ (m.arrow.1.2 _ path.rank).1
  have ar := ord_mem a₁.inc.1.1 rd
  have pack := book_tables dst.loc.toFiniteCore kp view.cx view.ck cover core bound closed od ar
    wd yx jx lc tc arrow tables path.views
  have low := wide_selects dst.loc bx view.ina wb view.wc view.ib (cover.2.1 _ view.ib)
  exact ⟨arrow,land dst dst (tx _ view.cx) (tx _ view.cx) cover cover bound low
    (room.choice _ now.book.below) arrow span (ar.1 _ arrow.above _ wd) pack⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
