import IU13BMountNearDuoSheetReaderExecution
import IU13BMountNearDuoSheetReaderPinnedLink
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

include ex
theorem Execution.fit (nw : M.mem n M.omega) (atA : Aₛ.At U n) :
    Aₛ.Fits p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ n :=
  ex.system.at_stage ex.ok ex.run nw atA

include sel
theorem Selected.even (nw : M.mem n M.omega) :
    Passage p₀ I₀ E₀ d u R (M.app V μ) Aₛ.X Bₛ.X Aₛ.f Bₛ.f g Aₛ.h Aₛ.turn Aₛ.i ∧
      M.mem (M.app (M.app Bₛ.f p₀.score) (ready M Bₛ.h))
        (M.app g (M.app (M.app Aₛ.f p₀.score) (ready M Aₛ.h))) ∧
      M.mem Aₛ.i ξ ∧ M.mem ξ Bₛ.i ∧ M.mem (M.app g Aₛ.i) Bₛ.i := by
  obtain ⟨_,_,c⟩ := sel.2.2.2.1
  exact ⟨c.passage ex.data (ex.fit (M.laws.infinity.1.2 _ nw) sel.2.1),
    c.turn.drop,c.joint.2.2.2.2.2.1,c.turn.newer,c.turn.older⟩

theorem Selected.node (nw : M.mem n M.omega) :
    M.sub Aₛ.turn.s p ∧ Current.At M (M.app F Tree) Aₛ.turn.s Aₛ.turn.t H ∧
      M.Map H Aₛ.turn.k (M.app F Γ) ∧ M.atPair e₁.atoms.domain v ξ ∧
      StageRoom M δ θ μ V P ∧ Elementary M (M.app V μ) P F := by
  obtain ⟨_,_,c⟩ := sel.2.2.2.1
  obtain ⟨_,_,_,_,stage,_,_,hm,node,_⟩ := c.joint
  obtain ⟨room,dom⟩ := c.origin_room ex.data.seed
  exact ⟨ex.system.segment ex.ok ex.run ex.bits nw sel.1,node,hm,dom,room,stage.1⟩

theorem Selected.first_link (nw : M.mem n M.omega) (positive : Aₛ.turn.k ≠ M.empty)
    (zero : Aₛ.turn.l = M.empty) (atC : Cₛ.At U M.empty) :
    RankLink p₀ (M.app V μ) Aₛ P F H (M.app V μ) (M.app Cₛ.charts M.empty)
      M.empty w₀ τ₀ M.empty M.empty π := by
  have birth := ex.system.birth ex.run atC
  obtain ⟨l,mem⟩ := birth.memory
  have row : RowAt p₀ Cₛ M.empty l M.empty M.empty w₀ Cₛ.bit M.empty (M.app V μ) M.empty
      (M.app Cₛ.charts M.empty) := ⟨birth.1,birth.2.1,rfl,mem⟩
  exact Pinned.assigned ex.system ex.data ex.ok ex.run sel.2.2.2.2 nw sel.1 positive
    (zero.symm ▸ atC : Cₛ.At U Aₛ.turn.l)
    (by rw [zero]; exact row : RowAt p₀ Cₛ Aₛ.turn.l l M.empty M.empty w₀ Cₛ.bit M.empty
      (M.app V μ) M.empty (M.app Cₛ.charts M.empty)) ex.data.seed.room ex.data.seed.stamp.dom
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

