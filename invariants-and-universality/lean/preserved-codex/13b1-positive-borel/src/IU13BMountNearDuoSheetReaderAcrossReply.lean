import IU13BMountNearDuoSheetReaderCrossingWay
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
theorem across_reply (wood : Woodin M δ) (names : ExactNames e₁) (rank : AllRanks e₁ J E₀)
    (sv : RuleSeven e₁) (linked : Attached e₁) (stable : Stable a₁)
    (pref : Preferred p₀ I₀ E₀)
    (old : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (past : FileAt p₀ I₀ E₀ Γ Catalog Table X f h₀ r₁.n i) 
    (src : IssuedFrom p₀ I₀ E₀ Γ Catalog Table P r₁.n r₁.k r₁.s r₁.t v ξ H)
    (issuer : StageLevel p₀ I₀ E₀ E U T (M.app O α) P F)
    (space : StageRoom M δ θ α O P)
    (stamp : MarkedReply e₁ r₁.k v ξ)
    (pair : PairRanks M δ i X P I η β C B)
    (cut : Shorter e₁ r₁.k r₁.u i x)
    (full : AcrossRanks a₁ (M.succ r₁.k) p Witness.query)
    (ans : Returned e₁ F Catalog r₁.k r₁.s r₁.t H i x y ξ v)
    (iss : RegisteredIssue M P M.omega δ C B β i v (M.app F a₁.codes) (M.succ (M.succ r₁.k))
      p (M.app a₁.enc M.empty) (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) ξ) :
    AcrossReply p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ P F r₁ i β C B x p v ξ := by
  have now := old.valid
  have room := old.room
  obtain ⟨ρ,rd,L,lx,Y,yx,j,jx,l,lc,t,tc,A,ac,J',_,br,vl,di,ja,vj,link,encl,xr,tests⟩ := iss
  have wi := (ord_mem a₁.inc.1.1 now.book.below).1 _ now.older _ now.stage.cut.strong.2.1
  obtain ⟨arrow,N,g,land⟩ := paired_plane issuer space room pair wi rd lx yx jx lc tc di
  rw [←map_at arrow.elem.1 ja] at vj
  have vg := (land.read _ ac _ vl).mpr vj
  obtain ⟨h,way,path,newroom⟩ := crossing_way rank old issuer space rd lx encl arrow land
  have view := cut_of_pair pair pair.2.1
  have low := landed_low a₁.inc now.rows pair arrow di land _ vl
  have m := now.stage.cut
  have k := now.stage.kit
  have ok := relay_legal m way.next.cut way.comp land.arrow (m.target _ view.cp _ ac)
    k.rank k.codes k.stock k.rows.filter now.stage.fix k.under sv linked stable now.move.legal.2.1
    full now.book cut link issuer.returns.codes_back ans vg
  have act := responses m way.next.cut way.comp land.arrow k.stock.data k.rows pref k.labels
    k.stock.dx now.move now.book.image.2.1 ok
  refine ⟨ρ,L,Y,j,l,t,A,N,g,h,rd,br,xr,lx,yx,jx,lc,tc,ac,vl,encl,arrow,di,land,vj,vg,link,way,path,
    newroom,low,ok,tests,act,?_⟩
  intro flag want x₁ y₁ r₂ k₁ a
  obtain ⟨keep,valid⟩ := carry_guarded_at rank sv names now room.cm.1.1 room.lev room.dm way path low ok a
  obtain ⟨z,D,S,common⟩ := land.cut (stage_regStock now.stage room) m.target view.between view.bound
    view.left view.cp view.wc arrow (ord_mem a₁.inc.1.1 rd) tests a
  exact ⟨keep,⟨valid,newroom,way.marked a old.records low ok stamp⟩,
    way.file wood now past land.fixed a valid stamp src common⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

