import IU13BMountNearDuoSheetReaderAssignment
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

variable {Dₛ : Snapshot M} {g' v' ξ' π' : M.obj}

include ex sel
theorem Selected.prior_link (nw : M.mem n M.omega) (positive : Aₛ.turn.k ≠ M.empty)
    (jw : M.mem j M.omega) (eq : Aₛ.turn.l = M.succ j)
    (prev : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G j Cₛ Dₛ P₁ G₁ H₁ g' v' ξ' π') :
    RankLink p₀ (M.app V μ) Aₛ P F H P₁ G₁ H₁ v' ξ' Cₛ.turn.k Cₛ.turn.t π := by
  obtain ⟨_,_,edge⟩ := prev.2.2.2.1
  obtain ⟨room,dom⟩ := edge.origin_room ex.data.seed
  have row := edge.row (ex.fit jw prev.1)
  rw [←eq] at row
  exact Pinned.assigned ex.system ex.data ex.ok ex.run sel.2.2.2.2 nw sel.1 positive
    (eq.symm ▸ prev.2.1 : Dₛ.At U Aₛ.turn.l) row room dom

theorem Selected.pointer (nw : M.mem n M.omega) (positive : Aₛ.turn.k ≠ M.empty) :
    M.mem Aₛ.turn.l (M.succ n) := by
  rw [←(ex.fit nw sel.1).date]
  exact (sel.2.2.2.2.resolve_left (fun h => positive h.1)).2.1

theorem Selected.arrow (nw : M.mem n M.omega) (positive : Aₛ.turn.k ≠ M.empty) :
    Elementary M (M.app Aₛ.models Aₛ.turn.l) P π ∧
      M.sub (M.app π (M.app Aₛ.labels Aₛ.turn.l)) H ∧
      Chained M (M.app V μ) Aₛ.turn.l (M.app Aₛ.charts Aₛ.turn.l) π F := by
  have now := ((ex.fit nw sel.1).chart.1.live ex.data).turn
  obtain ⟨_,before,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,_,_,mount,sub,chain,_⟩ :=
    sel.2.2.2.2.resolve_left (fun h => positive h.1)
  have room : StageRoom M δ θ μ V (M.app Aₛ.models Aₛ.turn.l) := by
    obtain ⟨_,_,Q,_,_,_,_,_,rfl,_,src,_⟩ := (ex.fit nw sel.1).chart.1.1.2.2.2.2.2.1 _ before
    rcases src with ⟨_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,stage,_⟩
    · rw [e]
      exact ex.data.seed.room
    obtain ⟨_,_,root,r⟩ := ex.data.seed.anchor
    exact ((moving_stage_iff root r).mp stage).2
  exact ⟨(mount.identify now.valid.stage now.room room).2.arrow,sub,chain⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

