import IU13BMountPolicyCodeMoved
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

variable {p₀ : Policy e Clock νH} {r₀ : GStarRound M}

variable {hist : M.obj}

theorem Turn.movements (a : Turn p₀ hist r₀) (wood : Woodin M δ) (seven : RuleSeven e)
    (agree : AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (vm : M.Map X r₀.k Γ)
    (row : Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree r₀.k X r₀.u νL) :
    ∃ d x τ w g h, M.atPair e.atoms.domain r₀.u d ∧
      M.mem (M.ordered (M.ordered r₀.s r₀.t) X) Tree ∧
      OddComparison e νH r₀.k X r₀.s r₀.t r₀.u d x τ w g h ∧
      ∀ z, M.mem z δ → Moved e νH r₀.k d x τ w g z := by
  obtain ⟨d,x,τ,w,g,h,ud,hit,cmp,moves⟩ := a.packet wood seven agree present tree empty vm row
  exact ⟨d,x,τ,w,g,h,ud,hit,cmp,fun _ zd => cmp.moved wood p₀.guard.gap p₀.guard.bound
    p₀.guard.above a.legal.2.1 vm moves zd⟩

def FirstMove (a₀ : Materials M δ W θ Tower νL Pool Par) (Tree Clock Sub νH : M.obj) :=
  ∃ H C, ∃ e : Equipped a₀ Tree Sub H C, ∃ p₀ : Policy e Clock νH, RuleSeven e ∧
    ∃ r : GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.k = M.empty ∧
      r.s = M.empty ∧ r.t = M.empty ∧ M.mem r.u e.atoms.root ∧
      Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree r.k M.empty r.u νL ∧
      ∃ d x τ w g h, M.mem M.two d ∧ M.atPair e.atoms.domain r.u d ∧
      OddComparison e νH r.k M.empty r.s r.t r.u d x τ w g h ∧
      ∀ z, M.mem z δ → Moved e νH r.k d x τ w g z

theorem Commences.move (a : Commences a₀ Tree Clock Subtype νH) (wood : Woodin M δ) :
    FirstMove a₀ Tree Clock Subtype νH := by
  obtain ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,τ,w,g,h,td,ud,cmp,moves,_⟩ := a
  have vm : M.Map M.empty r.k M.empty := by rw [rk]; exact Calculus.empty_map M _
  exact ⟨H,C,e,p,s,r,turn,rn,rk,rs,rt,root,row,d,x,τ,w,g,h,td,ud,cmp,fun _ zd =>
    cmp.moved wood p.guard.gap p.guard.bound p.guard.above turn.legal.2.1 vm moves zd⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
