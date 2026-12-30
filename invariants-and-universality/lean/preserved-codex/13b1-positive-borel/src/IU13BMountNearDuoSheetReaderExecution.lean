import IU13BMountNearDuoSheetReaderArrows
import IU13BMountNearDuoSheetReaderStrategy
import IU13BMountNearDuoSheetReaderLogInput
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

structure Execution (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G : M.obj) : Prop where
  ok : DefaultEmpty M
  data : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀
  system : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right
  run : LoggedRun M Clock K D left right z U
  bits : Bits M U p
  read : Current.Read M Clock p z r
  arrows : Arrows p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G

theorem Played.executions (play : Played a₁ Tree Clock Γ νH g) (ok : DefaultEmpty M) :
    ReplyCausal M g ∧
      ∃ Sub H C, ∃ e : Equipped a₁ Tree Sub H C, ∃ policy : Policy e Clock νH,
        ∃ I₀ E₀ Catalog Table d u R μ V τ w D K left right,
          RecordedOpening policy I₀ E₀ Γ Catalog Table d u R μ V τ w ∧
          ∀ z, M.mem z (M.power M.omega) → ∃ U p G,
            Execution policy I₀ E₀ Γ Catalog Table d u R μ V τ w D K left right z (M.app g z) U p G := by
  obtain ⟨s,h,c,e,policy,i,e',a,b,d,u,R,μ,V,τ,w,D,K,l,r,opening,sys,cau,runs⟩ := play
  refine ⟨cau,s,h,c,e,policy,i,e',a,b,d,u,R,μ,V,τ,w,D,K,l,r,opening,?_⟩
  intro z hz
  obtain ⟨U,p,run,bits,read⟩ := runs _ hz
  obtain ⟨G,arrows⟩ := sys.arrows ok run
  exact ⟨U,p,G,ok,opening.1,sys,run,bits,read,arrows⟩

def Selected (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G j : M.obj)
    (A B : Snapshot M) (P F H g v ξ π : M.obj) :=
  A.At U j ∧ B.At U (M.succ j) ∧ M.app G j = M.ordered g π ∧
    (∃ flag want, Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ A B P F H g v ξ flag want) ∧
    Pinned p₀ Z A P F H π

theorem Execution.select
    (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
    (jw : M.mem j M.omega) :
    ∃ A B : Snapshot M, ∃ P F H g v ξ π,
      Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G j A B P F H g v ξ π := by
  obtain ⟨A,B,a,b,P,F,H,g,v,ξ,flag,want,π,eq,c,pin⟩ := ex.arrows.2 _ jw
  exact ⟨A,B,P,F,H,g,v,ξ,π,a,b,eq,⟨flag,want,c⟩,pin⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

