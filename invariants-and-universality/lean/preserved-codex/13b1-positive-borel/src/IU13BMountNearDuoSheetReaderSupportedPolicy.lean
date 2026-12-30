import IU13BMountNearDuoSheetReaderRankSelected
import IU13BMountNearDuoSheetReaderReservedStrategy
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

variable {S₀ : M.obj}
variable (fr : ScoreFrame p₀ Q S₀ H) (entry : M.mem (M.ordered Q H) (M.app V μ))

variable {ζ₀ ζ₁ g₀ B₁ : M.obj}
variable (sc : Scale M δ H ζ₀ ζ₁ g₀) (lx : M.mem ζ₁ (M.app V μ))

variable (res : Reserve p₀ Q S₀ H ζ₀ ζ₁ g₀ N)
variable (j₀ : M.mem (provision M Q H ζ₁ N) (M.app V μ))
def SupportedStrategy (a : Materials M δ W θ Tower νL (M.app W δ) M.empty)
    (Tree Clock Γ νH g : M.obj) :=
  ReplyCausal M g ∧
    ∃ Sub H C, ∃ e : Equipped a Tree Sub H C, ∃ policy : Policy e Clock νH,
      ∃ I₀ E₀ Catalog Table d u R μ V τ w D K left right Q S₀ Z ζ₀ ζ₁ g₀ N,
        Reserve policy Q S₀ Z ζ₀ ζ₁ g₀ N ∧ M.mem (provision M Q Z ζ₁ N) (M.app V μ) ∧
        RecordedOpening policy I₀ E₀ Γ Catalog Table d u R μ V τ w ∧
        ∀ z, M.mem z (M.power M.omega) → ∃ U p G L O J T A F,
          Execution policy I₀ E₀ Γ Catalog Table d u R μ V τ w D K left right z (M.app g z) U p G ∧
          Iterated M Clock (M.app V μ) U G L O J T A F ∧
          SupportedRun policy I₀ E₀ Γ Catalog d (M.app V μ) τ w U G

theorem PlayRanks.supported (play : PlayRanks a₁ Tree Clock Γ νH) (ok : DefaultEmpty M)
    (wood : Woodin M δ) (clk : NativeGstar.GStarBinaryClock M Clock)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ)) :
    ∃ g, SupportedStrategy a₁ Tree Clock Γ νH g := by
  obtain ⟨s,h,b,e,names,p,I₀,E₀,_,rank,ord,pref,_,_,⟨Catalog,Table,plan,init⟩,_⟩ := play
  obtain ⟨Q,S₀,H,ζ₀,ζ₁,g₀,N,frame⟩ := reserve ok p
  obtain ⟨d,u,R,μ,V,τ,w,entry,_,op⟩ :=
    init.opening names wood agree present tree delay stable rank gap ord pref cf dt ht plan
      M.omega a₁.inc.2.1 (provision M Q H ζ₁ N)
  obtain ⟨D,K,left,right,sys,box⟩ := op.retains ok clk
  obtain ⟨g,causal,runs⟩ := sys.replies ok
  refine ⟨g,causal,s,h,b,e,p,I₀,E₀,Catalog,Table,d,u,R,μ,V,τ,w,D,K,left,right,Q,S₀,H,ζ₀,ζ₁,g₀,N,frame,entry,op,?_⟩
  intro z hz
  obtain ⟨U,p,run,bits,read⟩ := runs _ hz
  obtain ⟨G,arrows,sg⟩ := sys.supported_arrows box ok run
  have ex : Execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z (M.app g z) U p G :=
    ⟨ok,op.1,sys,run,bits,read,arrows⟩
  obtain ⟨L,O,J,T,A,F,it⟩ := ex.iteration
  exact ⟨_,_,_,_,_,_,_,_,_,ex,it,sg⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


