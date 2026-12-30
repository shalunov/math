import IU13BMountPolicyCodeReadyReply
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

def Opening (a₀ : Materials M δ W θ Tower νL Pool Par) (Tree Clock Sub νH : M.obj) :=
  ∃ H C, ∃ e : Equipped a₀ Tree Sub H C, ∃ p₀ : Policy e Clock νH, RuleSeven e ∧
    ∃ r : GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = M.empty ∧
      r.s = M.empty ∧ r.t = M.empty ∧ M.mem r.u e.atoms.root ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree r.k M.empty r.u νL ∧
      ∃ d x g h, M.mem M.two d ∧ M.atPair e.atoms.domain r.u d ∧
        MovesAt a₀ νH d (M.succ r.k) g ∧
        ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧ ReadyReply e νH r.k M.empty r.s r.t r.u d x τ w g h

theorem Commences.opening (a : Commences a₀ Tree Clock Subtype νH) (wood : Woodin M δ)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (tree : M.mem Tree (M.app Tower νL)) (delay : Current.Delay M D T Γ Tree) :
    Opening a₀ Tree Clock Subtype νH := by
  obtain ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,τ,w,g,h,td,ud,cmp,moves,_⟩ := a
  refine ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,g,h,td,ud,moves,?_⟩
  intro z zd
  have vm : M.Map M.empty r.k Γ := by rw [rk]; exact Calculus.empty_map M _
  have node : M.mem (M.ordered (M.ordered r.s r.t) M.empty) Tree := by rw [rs,rt]; exact delay.start
  obtain ⟨ξ,v,zx,_,_,reply⟩ := cmp.replies cf dt wood s p.guard.gap p.guard.bound p.guard.above
    tree turn.legal.2.1 vm node moves zd
  exact ⟨ξ,v,zx,reply⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
