import IU13BMountNearDuoSheetReaderLiftedFile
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
theorem paired_plane
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (room : StageRoom M δ θ μ V X)
    (old : StageRoom M δ θ α F P)
    (pair : PairRanks M δ τ P X H η β C B) (wt : M.mem M.omega τ)
    (rd : M.mem ρ δ) (lx : M.mem L X) (yx : M.mem Y X) (jx : M.mem j X)
    (lc : M.mem l C) (tc : M.mem t C)
    (hit : Diagram M X M.omega C B Y j τ ρ L l t) :
    RelativeMap M C B Y j τ ρ L l t ∧
    ∃ N g, Landed M P X C Y j τ ρ (M.app f (M.app W δ)) l t L N g := by
  have cut := cut_of_pair pair pair.2.1
  have rows := image_wide_rows stage room.cm.1.1 room.lev room.dm
  have m := stage.cut
  have k := stage.kit
  have path := stage.returns
  have tx := m.target
  have src := room.work
  have tp := old.work.loc.trans
  have td := a₁.inc.1.1.1 _ cut.bound _ cut.between
  have ot := ord_mem a₁.inc.1.1 td
  have wb := cut.right.1.1 _ cut.between _ wt
  have bx := (sitting_level stage cut.bound).1
  obtain ⟨core,bound,closed⟩ := wide_local src.loc src.lists bx cut.right wb cut.wc'
  have span := indexed core cut.cx room.cut yx lx hit
  have arrow := relative_map room.cut cut.cx yx lx hit
  have small := room.shelter _ cut.bound cut.right _ cut.cx cut.wc'
  have large := old.shelter _ cut.bound cut.left _ cut.cp cut.wc
  have chain := lift_rankchain m.arrow m.source tx k.stock.dx k.stages k.rank
    (rank_chain a₁.inc a₁.stages)
  rw [stage.fix] at chain
  obtain ⟨A,ak,va,_⟩ := chain.1 _ cut.bound
  have eq := (rows _ cut.bound _ cut.cx cut.wc').1.unique va.1
  subst A
  obtain ⟨sect,sq,ds,_⟩ := path.regions
  have tr := (transport_local (trans_code 0) m.arrow m.source tx 0
    (fun _ => M.app W δ) k.rank (fun _ _ => k.rank)).mp (a₁.stages.trans a₁.inc.1.1 (at_top _ _))
  have tables := issuer_tables tp tx cut.cp cut.cx large cut.between ak (ds _ rd)
    yx jx arrow.elem.1 (tr _ ak) sect sq
  have kp := tx _ (m.arrow.1.2 _ path.rank).1
  have ar := ord_mem a₁.inc.1.1 rd
  have pack := book_tables src.loc.toFiniteCore kp cut.cx ak small core bound closed ot ar
    wt yx jx lc tc arrow tables path.views
  have low := wide_selects src.loc bx cut.right wb cut.wc' cut.between (small.2.1 _ cut.between)
  exact ⟨arrow,land old.work src (tp _ cut.cp) (tx _ cut.cx) large small bound low
    (old.choice _ td) arrow span (ar.1 _ arrow.above _ wt) pack⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

