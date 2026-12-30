import IU13BMountNearDuoSheetReaderSelectedIssuer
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
variable {r₂ r₃ : Loom.GStarRound M}
def Selection (p₀ : Policy e₁ Clock νH) (f X h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) :=
  r₁.k ≠ M.empty →
    ∃ r : Loom.GStarRound M, ∃ τ b, SelectedEntry p₀ f X h₀ r₁ r i τ ∧
      AcrossCovers a₁ (M.succ (M.succ r.k)) b (Face.oneDown Branch.query) ∧
      IssuerAt e₁ X i τ r.w r₁.u r₁.k b ∧
      ∃ β A B, M.mem β δ ∧ M.mem τ β ∧ RankInaccessibleAt M X β ∧
        M.mem A X ∧ WideRank M X β A ∧ M.mem B X ∧ WideRank M X τ B ∧
        ClosedAligned M X M.omega δ A B β τ r₁.u i b (M.app a₁.enc M.empty)
          (key a₁ r₁.k) (M.app e₁.payload r.w)

theorem selection (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (rank : AllRanks e₁ L E₀)
    (now : Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i)
    (room : StageRoom M δ θ μ V X) (past : MarkedTape p₀ f h₀ r₁.n i) :
    Selection p₀ f X h₀ r₁ i := by
  intro nz
  obtain ⟨r,τ,slot⟩ := select_marked names rank sv now past nz
  obtain ⟨b,high,law⟩ := slot.issuer names wood stable cf dt now room
  obtain ⟨β,bd,tb,ina,A,ax,wa,B,bx,wb⟩ := now.stage.pad_ranks wood _ slot.marked.small
  exact ⟨r,τ,b,slot,high,law,β,A,B,bd,tb,ina,ax,wa,bx,wb,law _ bd tb ina _ ax _ bx wa wb⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
