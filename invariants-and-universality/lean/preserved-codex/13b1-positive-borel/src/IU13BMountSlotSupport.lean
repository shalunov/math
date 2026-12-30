import IU13BMountSlotBoth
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


structure OrderedPolicy (p₀ : Policy e₁ Clock νH) (I₀ Γ : M.obj) : Prop where
  connected : Attached e₁
  seven : RuleSeven e₁
  moves : Plays p₀ Γ
  stockData : ∃ L, Preferred p₀ I₀ L ∧ ∀ u, M.mem u L → Placed e₁ u

variable {I₀ : M.obj} (pol : OrderedPolicy p₀ I₀ Γ)
  (active : M.mem (ready M h₀) I₀)
include pol turn active

theorem OrderedPolicy.places : Placed e₁ r₁.u := by
  obtain ⟨L,valid,read⟩ := pol.stockData
  exact read _ (valid.accepts _ _ turn active)

include nonzero cell prev in
theorem OrderedPolicy.nonempty :
    M.mem r₁.l r₁.n ∧ Loom.GStarPred M r₁.k r₂.k r₁.t r₂.t ∧
    M.app (M.app p₀.book.Inputs h₀) r₁.l = r₂.x ∧
    ∃ β args σ f h', M.mem δ β ∧
      Crossing e₁ r₂.w r₁.u (M.succ (M.succ r₂.k)) (M.succ (M.succ r₁.k))
        (triple M β) (M.succ β) args σ f h' ∧
      M.app h' M.empty = M.app f M.empty ∧ M.app h' (M.succ r₁.k) = β ∧
      M.mem (Policies.blank M) (M.app h' M.empty) ∧ Indexed M r₁.k h' ∧
      Current.NodeAt M r₁.k r₁.s r₁.t h' := by
  obtain ⟨ln,pr,inp,β,args,σ,f,h',db,c,cap,found,empty,seen,hit⟩ :=
    read_crossing turn nonzero cell pol.seven prev
  obtain ⟨_,kw,_,ut,ar,_⟩ := turn.legal
  have data := (OrderedPolicy.places turn pol active).reread ut ar kw c.nextLevel
    (below_top db) c.hm c.nextTruth
  have last := found.height kw data.1 cap.1 c.hm hit
  have eq := seen.tree kw empty data.1 data.2.1
  exact ⟨ln,pr,inp,β,args,σ,f,h',db,c,eq,last,by rw [eq]; exact empty,data.1,hit⟩

theorem OrderedPolicy.restore
    (delay : Current.Delay M D S Γ Tree)
    (jw : M.mem j M.omega) (vm : M.Map V j Γ) (old : Carries M Tree V νL r₁.k h)
    (ht : M.mem η (M.succ θ)) (hm : M.Map h M.omega (M.app Tower η))
    (truth : Loom.typeTruth M (M.app e₁.lang r₁.u) (M.app a₁.sats η) h (M.app e₁.payload r₁.u)) :
    η = M.succ νL ∧ ∃ X, M.Map X r₁.k Γ ∧ M.sub V X ∧ M.mem (M.ordered (M.ordered r₁.s r₁.t) X) Tree ∧
      NativeRule6Tuple M Tree X r₁.k νL h ∧
      Realized M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree r₁.k X r₁.u νL := by
  obtain ⟨_,kw,tm,ut,ar,_,_,sm,_,node,_⟩ := turn.legal
  rw [e₁.bx] at sm
  exact (OrderedPolicy.places turn pol active).reconstruct delay ut ar jw vm kw old ht hm truth sm tm node

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
