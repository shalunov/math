import IU13BMountNearDuoSheetReaderPocket
import IU13BMountNearDuoSheetReaderBorn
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

theorem Circuit.row
    (c : Circuit p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ Aₛ Bₛ P F H g v ξ flag want)
    (fit : Aₛ.Fits p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n) :
    RowAt p₀ Bₛ (M.succ n) Aₛ.turn.l Aₛ.turn.k Aₛ.turn.t v Bₛ.bit Aₛ.turn.s P H F := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,models,labels,charts⟩ := c.joint
  rw [←fit.date]
  exact ⟨models.2,labels.2,charts.2,c.memory⟩

include sys o ok run
theorem RunSystem.ground_row (nw : M.mem n M.omega) (atB : Bₛ.At U n) :
    ∃ A : Snapshot M, A.At U M.empty ∧ Birth p₀ I₀ E₀ d (M.app V μ) u τ₀ w₀ A ∧
      ∃ l, RowAt p₀ Bₛ M.empty l M.empty M.empty w₀ A.bit M.empty (M.app V μ) M.empty
        (M.app A.charts M.empty) := by
  obtain ⟨A,atA,_⟩ := (sys.valid ok run _ M.laws.infinity.1.1).snapshot
  have birth := sys.birth run atA
  obtain ⟨l,mem⟩ := birth.memory
  exact ⟨A,atA,birth,l,sys.preserve o ok run nw (origin_before nw) atA atB
    ⟨birth.1,birth.2.1,rfl,mem⟩⟩

theorem RunSystem.prior_row (nw : M.mem n M.omega) (old : M.mem (M.succ j) (M.succ n))
    (atB : Bₛ.At U n) :
    ∃ A C : Snapshot M, A.At U j ∧ C.At U (M.succ j) ∧
      ∃ P F H g v ξ flag want, Circuit p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ A C P F H g v ξ flag want ∧
        RowAt p₀ Bₛ (M.succ j) A.turn.l A.turn.k A.turn.t v C.bit A.turn.s P H F := by
  have sw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ old
  have jw := M.omega_ord.1 _ sw _ (at_top M j)
  obtain ⟨A,a,fit⟩ := (sys.valid ok run _ jw).snapshot
  obtain ⟨C,c,_⟩ := (sys.valid ok run _ sw).snapshot
  obtain ⟨P,F,H,g,v,ξ,flag,want,edge⟩ := sys.circuit ok run jw a c
  exact ⟨_,_,a,c,P,F,H,g,v,ξ,flag,want,edge,sys.preserve o ok run nw old c atB (edge.row fit)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

