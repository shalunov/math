import IU13BMountSlotTape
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

open IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {flag want h' : M.obj}

variable (turn : Turn p₀ h₀ r₁) (nonzero : r₁.k ≠ M.empty)
  (cell : M.atPair (M.app p₀.book.Tape h₀) r₁.l (Loom.packet r₂))
  (sv : RuleSeven e₁)
  (prev : ReadyReply e₁ νH r₂.k V r₂.s r₂.t u d x τ r₂.w g h)
include turn nonzero cell sv prev

theorem read_crossing :
    M.mem r₁.l r₁.n ∧ Loom.GStarPred M r₁.k r₂.k r₁.t r₂.t ∧
    M.app (M.app p₀.book.Inputs h₀) r₁.l = r₂.x ∧
    ∃ β args σ f h', M.mem δ β ∧
      Crossing e₁ r₂.w r₁.u (M.succ (M.succ r₂.k)) (M.succ (M.succ r₁.k))
        (triple M β) (M.succ β) args σ f h' ∧
      MaxOrdinal M (M.app Tower (M.succ β)) β ∧ Shows M r₁.k h' β ∧
      M.mem (Policies.blank M) (M.app f M.empty) ∧ Shows M r₁.k h' (M.app f M.empty) ∧
      Current.NodeAt M r₁.k r₁.s r₁.t h' := by
  obtain ⟨ln,pred,ex,inp⟩ := read_nonroot turn nonzero cell
  obtain ⟨_,kw,tm,ut,ua,_,_,sm,_,node,_⟩ := turn.legal
  rw [e₁.bx] at sm
  have cmp := prev.1
  obtain ⟨η,ξ,args,σ,f,h',step⟩ := crossing cmp.ready cmp.arity ut ua ex
  have ht := p₀.guard.bound
  have ho := ord_mem a₁.ord (below_le a₁.ord ht (at_top _ _))
  have lt := ho.1 _ p₀.guard.gap _ (at_top _ _)
  have b := below_top (below_le a₁.ord (below_top (below_le a₁.ord ht (at_top _ _))) lt)
  obtain ⟨β,db,rfl,rfl,tail⟩ := step.marked sv cmp.ready cmp.arity
    (M.laws.infinity.1.2 _ pred.1) b (below_top (below_top (below_top a₁.high)))
    cmp.lowerMap cmp.lowerTruth cmp.high cmp.cap cmp.root kw sm tm node
  exact ⟨ln,pred,inp,β,args,σ,f,h',db,step,tail⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
