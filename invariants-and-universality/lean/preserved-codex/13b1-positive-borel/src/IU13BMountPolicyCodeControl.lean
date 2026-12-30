import IU13BMountPolicyCodeInitial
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

variable {η bank : M.obj}

variable {p₀ : Start e Clock} {r₀ : GStarRound M}

def respond (r : GStarRound M) (w : M.obj) : GStarRound M :=
  {r with w := w, x := M.empty}

abbrev packet₀ (r : GStarRound M) := IU13B2.Dyadic.InternalTree.Loom.packet r

structure Control (p₀ : Start e Clock) (h : M.obj) (r : GStarRound M) : Prop where
  act : Action p₀ h r
  zero : r.x = M.empty
  reply : GStarI e.atoms r
  actual : M.atPair p₀.book.Ranked h (packet₀ r)
  accepted : M.mem (M.ordered h (packet₀ r)) p₀.posts
  phase : M.atPair p₀.edges (offered M h r) (answered M h r)
  reached : M.mem (answered M h r) p₀.reach
  drop : M.mem (M.app p₀.score (answered M h r)) (M.app p₀.score (offered M h r))

theorem Action.answer (a : Action p₀ h r₀)
    (leg : GStarI e.atoms (respond r₀ w))
    (mark : e.atoms.node w M.empty M.empty)
    (test : Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity w r₀.u) :
    Control p₀ h (respond r₀ w) := by
  let r := respond r₀ w
  have act : Action p₀ h r := ⟨a.hist,a.active,a.date,a.pointer,a.move,a.issued,a.decrease,a.legal⟩
  have typed := (e.selected_legal p₀.choices r a.legal.2.2.2.1).mpr ⟨leg,mark,test⟩
  have xb : M.mem r.x e.atoms.X := by
    rw [e.bx]
    exact below_top (at_top M M.empty)
  obtain ⟨hr,move⟩ := p₀.scheme.register r a.hist a.date a.pointer act.legal leg.1 xb
  obtain ⟨_,zp,_,edge⟩ := p₀.scheme.response r rfl hr typed move
  have key := (p₀.scheme.key move).2.2
  have notTurn := (p₀.scheme.graph.answer key).2
  obtain ⟨hit,lt⟩ := p₀.scheme.policies.open_other act.issued notTurn zp edge
  have post := (p₀.scheme.data.posts _).mpr ⟨_,_,a.hist,(p₀.scheme.ranked hr).2.1,rfl⟩
  exact ⟨act,rfl,leg,hr,post,edge,hit,lt⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
