import IU13BMountNearClimb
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

open IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {I₀ : M.obj}

def Ascends (p₀ : Policy e₁ Clock νH) (I₀ Γ : M.obj) :=
  ∀ h₀ r₁ r₂, Turn p₀ h₀ r₁ → M.mem (ready M h₀) I₀ → r₁.k ≠ M.empty →
    M.atPair (M.app p₀.book.Tape h₀) r₁.l (Loom.packet r₂) →
    ∀ V u d x τ g h, M.Map V r₂.k Γ →
    ReadyReply e₁ νH r₂.k V r₂.s r₂.t u d x τ r₂.w g h →
    M.mem r₁.l r₁.n ∧ Loom.GStarPred M r₁.k r₂.k r₁.t r₂.t ∧
    M.app (M.app p₀.book.Inputs h₀) r₁.l = r₂.x ∧
    ∃ d' x', M.atPair e₁.atoms.domain r₁.u d' ∧ Shorter e₁ r₁.k r₁.u d' x' ∧
      Climb e₁ Γ νH r₁.k r₁.s r₁.t V τ r₁.u d' x'


theorem ascend (pol : OrderedPolicy p₀ I₀ Γ) (moves : Shifts p₀ I₀ Γ)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (wood : Woodin M δ)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds) :
    Ascends p₀ I₀ Γ := by
  intro h₀ r₁ r₂ turn active nonzero cell V u d x τ g h vm prev
  obtain ⟨ln,pred,inp,d',ud,go⟩ :=
    moves h₀ r₁ r₂ turn active nonzero cell V u d x τ g h vm prev
  obtain ⟨_,_,_,_,_,_,_,_,_,cr,_⟩ := OrderedPolicy.nonempty turn nonzero cell prev pol active
  obtain ⟨_,kw,tm,ut,ua,_,_,sm,_,node,_⟩ := turn.legal
  rw [e₁.bx] at sm
  obtain ⟨x',cut⟩ := make_short wood ut ud ua kw cr.nextTruth
  exact ⟨ln,pred,inp,d',x',ud,cut,climb cf dt wood pol.seven p₀.guard.gap p₀.guard.bound
    tree empty agree present kw sm tm node cut go⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
