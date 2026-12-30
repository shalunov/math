import IU13BMountWitnessReceive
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
def WithRecord (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Sub νH : M.obj) :=
  ∃ H C, ∃ e : Equipped a₁ Tree Sub H C, ∃ p₀ : Policy e Clock νH, RuleSeven e ∧
    ∃ r : IU13B2.Dyadic.InternalTree.Loom.GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = M.empty ∧
      r.s = M.empty ∧ r.t = M.empty ∧ M.mem r.u e.atoms.root ∧
      Realized M M.empty M.omega Tower a₁.sats e.lang e.payload Tree r.k M.empty r.u νL ∧
      ∃ d x g h, M.mem M.two d ∧ M.atPair e.atoms.domain r.u d ∧
        MovesAt a₁ νH d (M.succ r.k) g ∧
        ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e νH r.k M.empty r.s r.t r.u d x τ w g h ∧
          (∃ p, AcrossRanks a₁ (M.succ r.k) p query ∧ Received e r νH d x τ w g p) ∧
          Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r.k)) τ (M.app e.payload w)


theorem first (op : Opening a₁ Tree Clock Subtype νH) (stable : Stable a₁)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH) :
    WithRecord a₁ Tree Clock Subtype νH := by
  have position := (((op.aligned cf dt).spanning cf dt).positioned cf dt)
  obtain ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,td,ud,moves,all⟩ := position
  refine ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,td,ud,moves,?_⟩
  have kw := turn.legal.2.1
  obtain ⟨c,full⟩ := compile a₁ (M.laws.infinity.1.2 _ kw)
  have vm : M.Map M.empty r.k M.empty := by rw [rk]; exact Calculus.empty_map M M.empty
  intro z zd
  obtain ⟨τ,w,zt,reply,pos,issued⟩ := all z zd
  have ua := turn.legal.2.2.2.2.1
  exact ⟨τ,w,zt,reply,⟨c,full,
    receive pos stable cf dt p.guard.bound p.guard.above gap reply.1 kw vm ua full⟩,issued⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
