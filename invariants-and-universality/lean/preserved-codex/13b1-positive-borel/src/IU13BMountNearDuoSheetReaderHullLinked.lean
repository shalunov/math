import IU13BMountNearDuoSheetReaderHullInput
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

def Jumps (M : ZFCModel.{0}) (δ P π τ : M.obj) :=
  M.mem M.omega τ ∧ M.mem τ δ ∧ M.mem τ P ∧ M.mem τ (M.app π τ) ∧
    ∀ x, M.mem x τ → M.app π x = x

theorem RankLink.critical (r : RankLink p₀ Z Aₛ P F H P₁ G₁ H₁ w τ k t π) :
    Jumps M δ P₁ π τ := by
  obtain ⟨_,ρ,_,_,_,_,_,_,_,_,_,m,a,land⟩ := r
  have cut := m.2.2.2.2.1
  have td := a₁.inc.1.1.1 _ m.2.1 _ a.above
  exact ⟨m.1,td,cut.1 _ cut.2.2.1 _ td,land.jump _ a.above,land.fixed⟩

variable {F₀ : M.obj}
include ex it in
theorem Selected.jumps (nw : M.mem n M.omega)
    (s : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F₀ H g v ξ π)
    (pos : Aₛ.turn.k ≠ M.empty) :
    ∃ τ, Jumps M δ (M.app L (M.succ (M.app Clock Aₛ.turn.l))) π τ := by
  have lw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ nw) _ (Selected.pointer ex s nw pos)
  rcases index_split ex.ok lw with z|⟨j,jw,e⟩
  · obtain ⟨C,atC,_⟩ := (ex.system.valid ex.ok ex.run _ M.laws.infinity.1.1).snapshot
    rw [z,it.net.clk.2.1,(it.net.initial (.inr rfl)).1]
    exact ⟨_,(Selected.first_link ex s nw pos z atC).critical⟩
  obtain ⟨C,D,P',F',H',g',v',ξ',π',prev⟩ := ex.select jw
  obtain ⟨_,_,edge⟩ := prev.2.2.2.1
  rw [e,it.net.at_odd ex jw prev.2.1,(edge.row (ex.fit jw prev.1)).model]
  exact ⟨_,(Selected.prior_link ex s nw pos jw e prev).critical⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

