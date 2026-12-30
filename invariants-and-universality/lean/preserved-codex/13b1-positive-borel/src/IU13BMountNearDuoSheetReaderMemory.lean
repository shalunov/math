import IU13BMountNearDuoSheetReaderTransition
import IU13BMountNearDuoSheetReaderHistoryEq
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

variable {l : M.obj}

def Memory (p₀ : Policy e₁ Clock νH) (j l k t w x s : M.obj) (A : Snapshot M) :=
  ∃ u, M.atPair (M.app (M.app A.f p₀.book.Tape) A.h) j (Loom.packet ⟨j,l,k,t,u,w,x,s⟩)

theorem code_memory (ok : DefaultEmpty M) (U : M.obj) (p₀ : Policy e₁ Clock νH)
    (j l k t w x s : M.obj) :
    CodeWith M (fun v => Event U (v 0) (Memory p₀ j l k t w x s)) := by
  apply code_event
  simp only [probe,Loom.packet,Memory]
  playcode ok

include o
theorem Memory.next
    (old : Memory p₀ j l k t w x s Aₛ)
    (jn : M.mem j Aₛ.turn.n)
    (c : Circuit p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want)
    (next : Bₛ.Fits p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ (M.succ n)) :
    Memory p₀ j l k t w x s Bₛ := by
  have way := c.passage o next
  obtain ⟨r,entry⟩ := (c.joint.1.1.live o).turn.valid.history _ jn
  obtain ⟨a,saved⟩ := old
  have eq := unique_slot way.now entry.saved (r₃ := ⟨j,l,k,t,a,w,x,s⟩) saved
  have cell := (way.retain c.turn _ jn _ entry).2
  rw [eq] at cell
  exact ⟨M.app g a,cell⟩

include sys
theorem RunSystem.remembers (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (nw : M.mem n M.omega) (jn : M.mem j (M.succ n)) (atA : Aₛ.At U j) (atB : Bₛ.At U n)
    (old : Memory p₀ j l k t w x s Aₛ) : Memory p₀ j l k t w x s Bₛ := by
  refine Event.get (propagate ok _ (code_memory ok U p₀ j l k t w x s) ⟨Aₛ,atA,old⟩ ?_ n nw jn) atB
  intro m mw jm ev
  obtain ⟨A,here,old'⟩ := ev
  obtain ⟨B,there,fit⟩ := (sys.valid ok run _ (M.laws.infinity.1.2 _ mw)).snapshot
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := sys.circuit ok run mw here there
  rw [←(sys.at_stage ok run mw here).date] at jm
  exact ⟨_,there,old'.next o jm c fit⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

