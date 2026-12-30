import IU13BMountNearDuoSheetReaderRetainedSupport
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}
variable {π : M.obj}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)
variable (cur : Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ r₁ i models labels)
variable (keep : ChartHistory p₀ Γ Catalog d (M.app V μ) f h₀ r₁.n i models labels charts)

include o cur keep in
theorem Recorded.full_response (zd : M.mem z δ) :
    ∃ P F H N g h v ξ models' labels' charts' π,
      Forwarded p₀ (M.app V μ) X f h₀ i models labels charts r₁ P F H π ∧
      Supported M δ X P N g i ξ ∧
      RecordedChoice p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i z models labels N g h v ξ P F H ∧
      JointMove p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ X f h₀ i models labels charts r₁ P F H N g h v ξ models' labels' charts' ∧
      ∀ flag want, Pick M Clock r₁.n flag want →
      ∃ x y, ∃ r₂ : Loom.GStarRound M, ∃ k₀,
        Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀ ∧
        Charted p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ N h y k₀ models' labels' charts' r₂ := by
  obtain ⟨P,F,U,β,C,B,π,word,joined,pin⟩ := cur.retained_support o keep
  obtain ⟨_,_,delay⟩ := o.delay
  have empty : M.mem (Policies.blank M) Tree :=
    delay.read.mpr ⟨M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,Calculus.empty_map M _,
      Calculus.empty_map M _,fun j _ je => (M.laws.empty_spec j je).elim⟩
  obtain ⟨_,agree,present⟩ := o.agree
  obtain ⟨_,rank⟩ := o.ranks
  obtain ⟨_,_,_,prep⟩ := o.seed.answer
  obtain ⟨_,rt,_⟩ := (e₁.auth _ _ _).mp prep.1.root
  obtain ⟨_,_,pair⟩ := word.2.2.2
  have live := cur.live o
  obtain ⟨p,full,x,cut,xe,H,vm,sub,node,lo,hi,record,go⟩ := answer_at o.names o.wood
    o.order.seven agree present o.tree empty rt o.stable rank o.gap o.order.connected o.pref o.cf o.dt
    o.ht live.turn live.log live.played word.2.2.1 pair
  obtain ⟨y,ξ,v,zy,ans,mark,src,ρ,L,Y,j,l,t,A,N,g,h,rd,br,xr,lp,yp,jp,lc,tc,ac,vl,encl,arrow,
    di,land,vj,vg,link,way,path,newroom,low,ok,tests,act,next⟩ := go _ zd
  obtain ⟨models',mm,ms⟩ := cur.2.1.append P
  obtain ⟨labels',lm,ls⟩ := cur.2.2.append H
  obtain ⟨charts',cm,cs⟩ := keep.1.append F
  have chosen : RecordedChoice p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i z models labels N g h v ξ P F H :=
    ⟨U,β,C,B,word,p,full,x,cut,xe,vm,sub,node,lo,hi,record,y,zy,ans,mark,src,ρ,L,Y,j,l,t,A,rd,br,xr,
      lp,yp,jp,lc,tc,ac,vl,encl,arrow,di,land,vj,vg,link,way,path,newroom,low,ok,tests⟩
  have now := live.turn.valid
  have view := cut_of_pair pair pair.2.1
  have st := word.2.2.1.1
  have stage := (moving_stage_iff now.stage live.turn.room).mpr ⟨st,word.2.2.1.2.1⟩
  have dt := (ord_mem a₁.inc.1.1 ans.small).1 _ ans.past _ now.older
  have base : BasedSource e₁ Γ Catalog d (M.app V μ) τ₀ w₀ P r₁.n r₁.k r₁.s r₁.t v ξ H :=
    .inr ⟨live.played,F,i,x,y,stage,dt,vm,node,ans⟩
  have row : ChartAt e₁ Γ Catalog d (M.app V μ) P H F r₁.k r₁.s r₁.t v :=
    ⟨stage,vm,node,i,x,y,ξ,dt,ans⟩
  have wi := (ord_mem a₁.inc.1.1 now.book.below).1 _ now.older _ now.stage.cut.strong.2.1
  have hit := mounted view now.stage.cut.target st.cut.target now.stage.insideδ st.insideδ wi rd br
    lp yp jp lc tc (ord_mem a₁.inc.1.1 rd) di land
  have incoming := supported a₁.inc.1.1 ans.past xr hit encl tests
  refine ⟨P,F,H,N,g,h,v,ξ,models',labels',charts',π,pin H sub,incoming,chosen,⟨⟨cur,keep⟩,⟨U,joined,sub⟩,chosen.even,
    ok,stage,ans.past,ans.small,vm,node,⟨x,y,ans⟩,ms,ls,cs⟩,?_⟩
  intro flag want pick
  obtain ⟨b,y',r₂,k₀,move⟩ := act _ _ pick
  obtain ⟨_,tracked,log⟩ := next _ _ _ _ _ _ move
  have nz : r₂.n ≠ M.empty := by
    have lt : M.mem r₁.n r₂.n := by rw [move.date]; exact at_top _ _
    intro eq
    rw [eq] at lt
    exact M.laws.empty_spec _ lt
  have live' : InPlay p₀ I₀ E₀ Γ Catalog Table d u R μ V N h y' r₂ k₀ := ⟨live.data,tracked,log,nz⟩
  obtain ⟨_,_,_,common⟩ := land.cut (stage_regStock now.stage live.turn.room) now.stage.cut.target
    view.between view.bound view.left view.cp view.wc arrow (ord_mem a₁.inc.1.1 rd) tests move
  have tape := way.based o.wood now cur.1.2.2.2.2.2.1 land.fixed move tracked.valid base st common ms ls
  exact ⟨b,y',r₂,k₀,move,live'.recorded tape (move.date.symm ▸ mm) (move.date.symm ▸ lm),
    way.advance_charts keep move tracked.valid row ms ls cm cs⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


