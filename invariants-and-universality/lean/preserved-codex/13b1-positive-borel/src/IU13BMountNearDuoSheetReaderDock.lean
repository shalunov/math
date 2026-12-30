import IU13BMountNearDuoSheetReaderLanded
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
theorem dock (dst : LocalStage M X) (src : LocalStage M P) (stock : Cut.LocalStock M P)
    (choice : Los.Selects M X d) (large : Sheltered M X δ) (small : Sheltered M P δ)
    (path : Returns e₁ τ u R Z P f L) (ranks : PairRanks M δ d X P L η β C B)
    (lx : M.mem L X) (reg : M.sub η L) (td : M.mem τ d)
    (rd : M.mem ρ δ) (lp : M.mem A P) (yp : M.mem Y P) (jp : M.mem j P)
    (lc : M.mem l C) (tc : M.mem t C)
    (hit : Diagram M P M.omega C B Y j d ρ A l t) :
    RelativeMap M C B Y j d ρ A l t ∧ ∃ N g, Landed M X P C Y j d ρ (M.app f (M.app W δ)) l t A N g := by
  obtain ⟨core,bound,closed⟩ := paired_local path dst.loc dst.lists ranks lx reg td
  obtain ⟨db,br,bd,ix,ip,cl,cx,cp,ax,ap,_⟩ := ranks
  have span := indexed core cp stock yp lp hit
  have arrow := relative_map stock cp yp lp hit
  have cover := large _ bd ix _ cx ax
  have shelter := small _ bd ip _ cp ap
  obtain ⟨sect,sq,ds,ls⟩ := path.regions
  have tp := src.loc.trans
  have tables := issuer_tables dst.loc.trans tp cx cp cover db (ls _ cl) (ds _ rd)
    yp jp arrow.elem.1 (fun _ h => ls _ (path.cut _ cl _ h)) sect sq
  have kp := tp _ (path.step.arrow.1.2 _ path.rank).1
  have od := ord_mem (ord_mem a₁.inc.1.1 bd) db
  have wd := od.1 _ td _ path.step.strong.2.1
  have ar := ord_mem a₁.inc.1.1 rd
  have pack := book_tables src.loc.toFiniteCore kp cp (ls _ cl) shelter core bound closed od ar
    wd yp jp lc tc arrow tables path.views
  have low := wide_selects dst.loc (dst.loc.trans _ lx _ (reg _ br)) ix
    (ix.1.1 _ db _ wd) ax db (cover.2.1 _ db)
  exact ⟨arrow,land dst src (dst.loc.trans _ cx) (tp _ cp) cover shelter bound low choice
    arrow span (ar.1 _ arrow.above _ wd) pack⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
