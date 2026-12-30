import IU13BMountWitnessAnswers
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

def Selected (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Γ νH : M.obj) :=
  ∃ S H C, ∃ e : Equipped a₁ Tree S H C, ∃ p : Policy e Clock νH,
    Attached e ∧ RuleSeven e ∧ Answers p Γ ∧
    ∃ r : IU13B2.Dyadic.InternalTree.Loom.GStarRound M, Turn p (origin M) r ∧
      r.n = M.empty ∧ r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
      M.mem r.u e.atoms.root ∧
      Realized M M.empty M.omega Tower a₁.sats e.lang e.payload Tree r.k M.empty r.u νL ∧
      ∃ d x g h c, M.mem M.two d ∧ M.atPair e.atoms.domain r.u d ∧
        MovesAt a₁ νH d (M.succ r.k) g ∧ AcrossRanks a₁ (M.succ r.k) c query ∧
        ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e νH r.k M.empty r.s r.t r.u d x τ w g h ∧
          Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r.k)) τ (M.app e.payload w) ∧
          Edges p r d x τ w g c

theorem selected (p₀ : Policy e₁ Clock νH) (link : Attached e₁) (seven : RuleSeven e₁)
    (all : Answers p₀ Γ) : Selected a₁ Tree Clock Γ νH := by
  obtain ⟨r,turn,rn,rk,rs,rt,root,_,d,ud,td⟩ := p₀.initial_turn
  obtain ⟨_,_,_,_,_,_,f,eq,rr,st,la,pa,_,fm,tr,top,truth⟩ := (e₁.root _).mp root
  have row : Realized M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree r.k M.empty r.u νL := by
    rw [rk]
    exact ⟨_,_,_,_,_,f,eq,rr,st,la,pa,fm,
      slots_iff.mpr ⟨tr,fun _ _ h => (M.laws.empty_spec _ h).elim,top⟩,truth⟩
  have vm : M.Map M.empty r.k Γ := by rw [rk]; exact Calculus.empty_map M _
  obtain ⟨d',x,g,h,c,ud',_,move,full,co⟩ := all _ _ turn _ vm row
  have eqd := (map_at e₁.dm ud').symm.trans (map_at e₁.dm ud)
  subst d'
  exact ⟨_,_,_,e₁,p₀,link,seven,all,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,c,td,ud,move,full,co⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
