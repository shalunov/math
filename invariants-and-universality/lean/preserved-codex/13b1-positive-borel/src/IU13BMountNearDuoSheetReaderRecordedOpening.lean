import IU13BMountNearDuoSheetReaderPlayRanks
import IU13BMountNearDuoSheetReaderRecordedStart
import IU13BMountNearDuoSheetReaderRecordedDecision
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
variable {root : M.obj}

def RecordedOpening (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ : M.obj) :=
  RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ ∧
  ∃ P g models labels, M.app models M.empty = M.app V μ ∧ M.app labels M.empty = M.empty ∧
    ∃ r : Loom.GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.u = u ∧
      r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
      ∀ b, M.mem b M.two → ∃ y, ∃ r₂ : Loom.GStarRound M, ∃ i,
        Recorded p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ P g y r₂ i models labels ∧
        Following p₀ I₀ E₀ (origin M) r g P d τ₀ w₀ M.empty b b y r₂ i ∧
        r₂.n = M.one ∧ M.app (M.app (M.app g p₀.book.Inputs) y) M.empty = b

theorem HasPlay.opening
    (init : HasPlay p₀ I₀ E₀ Γ Catalog Table)
    (names : ExactNames e₁) (wood : Woodin M δ)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (rank : AllRanks e₁ J E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (ord : OrderedPolicy p₀ I₀ Γ) (pref : Preferred p₀ I₀ E₀)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ))
    (plan : PlayPlan p₀ I₀ E₀ Γ Catalog Table) (z' : M.obj) (zd' : M.mem z' δ) (U : M.obj) :
    ∃ d u R μ V τ w, M.mem U (M.app V μ) ∧ M.mem z' τ ∧
      RecordedOpening p₀ I₀ E₀ Γ Catalog Table d u R μ V τ w := by
  obtain ⟨_,r,turn,n,k,s,t,_,d,x,g,h,c,_,_,_,_,raw,cpl,all⟩ := init
  obtain ⟨τ,w,z't,ans,_,paid,_,_,bounds⟩ := all z' zd'
  obtain ⟨z,_,ina,zd,tz,ρ,i,α,E,P,T,c₀,j,a,y,C,B,J,f,zr,_,reg,_,_,_,ad,_,_,_,family⟩ :=
    bounds z' zd'
  obtain ⟨μ,V,P',f',R,stage,_,_,_,_,_,_,um,stock,m,_,data,room,go⟩ := family U
  have level := start_level cf dt ad stage stock m
  have a := ans.1
  have stamp : MarkedReply e₁ r.k w τ := ⟨a.small,a.ready,a.dom,a.arity,a.issued,raw,cpl,paid⟩
  have seed : PlaySeed p₀ I₀ E₀ Γ Catalog Table d r.u R μ V τ w := by
    refine ⟨data,⟨P',f',level,room⟩,⟨r,turn,n,rfl,k,s,t⟩,⟨x,g,h,?_⟩,k ▸ stamp⟩
    rwa [k,s,t] at ans
  obtain ⟨models,mm,mv⟩ := first_graph M (M.app V μ)
  obtain ⟨labels,lm,lv⟩ := first_graph M M.empty
  refine ⟨d,r.u,R,μ,V,τ,w,um,z't,⟨seed,wood,stable,names,ord,pref,⟨_,rank⟩,plan,
    ⟨D,S,delay⟩,⟨Worlds,agree,present⟩,tree,gap,cf,dt,ht⟩,P',f',models,labels,mv,lv,r,turn,n,rfl,k,s,t,?_⟩
  intro b bb
  obtain ⟨y',r₂,i',live,follow,_,_,_,_,_,one,first⟩ := go b bb
  exact ⟨y',r₂,i',recorded_start stage n k s t reg tz ina zr zd live follow one mm lm mv lv,
    follow,one,first⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
