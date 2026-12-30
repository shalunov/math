import IU13BMountReplyPlayed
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
def Plays (p₀ : Policy e₁ Clock νH) (Γ : M.obj) :=
  ∀ h₀, ∀ r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M, Turn p₀ h₀ r₁ →
    ∀ X, M.Map X r₁.k Γ →
    Realized M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree r₁.k X r₁.u νL →
    ∃ d x g h p, M.atPair e₁.atoms.domain r₁.u d ∧
      M.mem (M.ordered (M.ordered r₁.s r₁.t) X) Tree ∧
      MovesAt a₁ νH d (M.succ r₁.k) g ∧ AcrossRanks a₁ (M.succ r₁.k) p query ∧
      ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧
        ReadyReply e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h ∧
        Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r₁.k)) τ (M.app e₁.payload w) ∧
        Played p₀ h₀ r₁ d x τ w g p

theorem plays (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (all : Answers p₀ Γ) :
    Plays p₀ Γ := by
  intro h₀ r₁ turn X vm row
  obtain ⟨d,x,g,h,p,ud,node,move,query,co⟩ := all h₀ r₁ turn X vm row
  refine ⟨d,x,g,h,p,ud,node,move,query,?_⟩
  intro z zd
  obtain ⟨τ,w,zt,ready,sl,edge⟩ := co _ zd
  exact ⟨τ,w,zt,ready,sl,played turn cf dt edge⟩

def Responding (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Γ νH : M.obj) :=
  ∃ S H C, ∃ e : Equipped a₁ Tree S H C, ∃ p : Policy e Clock νH,
    Attached e ∧ RuleSeven e ∧ Plays p Γ ∧
    ∃ r : IU13B2.Dyadic.InternalTree.Loom.GStarRound M, Turn p (origin M) r ∧
      r.n = M.empty ∧ r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
      M.mem r.u e.atoms.root ∧
      Realized M M.empty M.omega Tower a₁.sats e.lang e.payload Tree r.k M.empty r.u νL ∧
      ∃ d x g h c, M.mem M.two d ∧ M.atPair e.atoms.domain r.u d ∧
        MovesAt a₁ νH d (M.succ r.k) g ∧ AcrossRanks a₁ (M.succ r.k) c query ∧
        ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e νH r.k M.empty r.s r.t r.u d x τ w g h ∧
          Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r.k)) τ (M.app e.payload w) ∧
          Played p (origin M) r d x τ w g c

theorem responding (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (sel : Selected a₁ Tree Clock Γ νH) : Responding a₁ Tree Clock Γ νH := by
  obtain ⟨S,H,C,e,p,att,seven,all,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,c,td,ud,move,full,co⟩ := sel
  refine ⟨S,H,C,e,p,att,seven,plays cf dt all,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,c,td,ud,move,full,?_⟩
  intro z zd
  obtain ⟨τ,w,zt,ready,sl,edge⟩ := co _ zd
  exact ⟨τ,w,zt,ready,sl,played turn cf dt edge⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
