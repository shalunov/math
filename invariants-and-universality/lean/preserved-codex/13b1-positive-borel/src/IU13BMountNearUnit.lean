import IU13BMountNearAscend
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
variable {I₀ : M.obj}

def FirstPlay (p₀ : Policy e₁ Clock νH) (I₀ : M.obj) :=
  M.mem (ready M (origin M)) I₀ ∧
  ∃ r : Loom.GStarRound M, Turn p₀ (origin M) r ∧
    r.n = M.empty ∧ r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
    M.mem r.u e₁.atoms.root ∧
    ∃ d x g h c, M.mem M.two d ∧ M.atPair e₁.atoms.domain r.u d ∧
      MovesAt a₁ νH d (M.succ r.k) g ∧ AcrossRanks a₁ (M.succ r.k) c Witness.query ∧
      ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e₁ νH r.k M.empty r.s r.t r.u d x τ w g h ∧
        Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r.k)) τ (M.app e₁.payload w) ∧
        Played p₀ (origin M) r d x τ w g c

theorem first_play (pol : OrderedPolicy p₀ I₀ Γ) : FirstPlay p₀ I₀ := by
  obtain ⟨_,pref,_⟩ := pol.stockData
  obtain ⟨r,turn,rn,rk,rs,rt,root,_,d,ud,td⟩ := p₀.initial_turn
  obtain ⟨_,_,_,_,_,_,f,eq,rr,st,la,pa,_,fm,tr,top,truth⟩ := (e₁.root _).mp root
  have row : Realized M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree r.k M.empty r.u νL := by
    rw [rk]
    exact ⟨_,_,_,_,_,f,eq,rr,st,la,pa,fm,
      slots_iff.mpr ⟨tr,fun _ _ h => (M.laws.empty_spec _ h).elim,top⟩,truth⟩
  have vm : M.Map M.empty r.k Γ := by rw [rk]; exact Calculus.empty_map M _
  obtain ⟨d',x,g,h,c,ud',_,move,full,co⟩ := pol.moves _ _ turn _ vm row
  have eqd := (map_at e₁.dm ud').symm.trans (map_at e₁.dm ud)
  subst d'
  exact ⟨pref.start,r,turn,rn,rk,rs,rt,root,d,x,g,h,c,td,ud,move,full,co⟩

def EquippedPlay (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (Tree Clock Γ νH : M.obj) :=
  ∃ Sub H C, ∃ e : Equipped a₁ Tree Sub H C, ExactNames e ∧ ∃ p : Policy e Clock νH, ∃ I₀,
    OrderedPolicy p I₀ Γ ∧ Shifts p I₀ Γ ∧ Ascends p I₀ Γ ∧ FirstPlay p I₀

theorem Selected.play (sel : Selected a₁ Tree Clock Γ νH)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (wood : Woodin M δ)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds) :
    EquippedPlay a₁ Tree Clock Γ νH := by
  obtain ⟨S,H,C,e,names,p,I,pol,moves⟩ := sel
  exact ⟨S,H,C,e,names,p,I,pol,moves,ascend pol moves cf dt wood tree empty agree present,first_play pol⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
