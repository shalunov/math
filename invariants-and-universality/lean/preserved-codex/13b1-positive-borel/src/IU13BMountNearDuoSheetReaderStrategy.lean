import IU13BMountNearDuoSheetReaderCausal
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

def Played (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty)
    (Tree Clock Γ νH g : M.obj) :=
  ∃ Sub H C, ∃ e : Equipped a₁ Tree Sub H C, ∃ p : Policy e Clock νH,
    ∃ I₀ E₀ Catalog Table d u R μ V τ w D K left right,
      RecordedOpening p I₀ E₀ Γ Catalog Table d u R μ V τ w ∧
      RunSystem p I₀ E₀ Γ Catalog d (M.app V μ) u τ w D K left right ∧
      ReplyCausal M g ∧ ∀ z, M.mem z (M.power M.omega) →
        Dialogue M Clock K D left right z (M.app g z)

theorem PlayRanks.strategy (play : PlayRanks a₁ Tree Clock Γ νH) (ok : DefaultEmpty M)
    (wood : Woodin M δ) (clk : NativeGstar.GStarBinaryClock M Clock)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ)) :
    ∃ g, Played a₁ Tree Clock Γ νH g := by
  obtain ⟨s,h,b,e,names,p,I₀,E₀,_,rank,ord,pref,_,_,⟨Catalog,Table,plan,init⟩,_⟩ := play
  obtain ⟨d,u,R,μ,V,τ,w,_,_,op⟩ :=
    init.opening names wood agree present tree delay stable rank gap ord pref cf dt ht plan
      M.omega a₁.inc.2.1 M.empty
  obtain ⟨D,K,left,right,sys⟩ := op.system ok clk
  obtain ⟨g,causal,runs⟩ := sys.replies ok
  exact ⟨g,s,h,b,e,p,I₀,E₀,Catalog,Table,d,u,R,μ,V,τ,w,D,K,left,right,op,sys,causal,runs⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

