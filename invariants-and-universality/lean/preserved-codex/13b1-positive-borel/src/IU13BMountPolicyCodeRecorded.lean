import IU13BMountPolicyCodeControl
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

abbrev enterBit (M : ZFCModel.{0}) (h : M.obj) (r : GStarRound M) (x : M.obj) :=
  M.ordered (M.ordered h (packet₀ r)) x

structure Recorded (p₀ : Start e Clock) (h : M.obj) (r : GStarRound M) (x h' : M.obj) : Prop where
  control : Control p₀ h r
  bit : M.mem x M.two
  target : M.mem h' p₀.book.H
  step : M.atPair p₀.raw (enterBit M h r x) h'
  reached : M.mem (ready M h') p₀.reach
  drop : M.mem (M.app p₀.score (ready M h')) (M.app p₀.score (answered M h r))
  length : M.app p₀.book.Length h' = M.succ r.n
  sub : M.sub (M.app p₀.book.Tape h) (M.app p₀.book.Tape h')
  stamp : M.app (M.app p₀.book.Tape h') r.n = packet₀ (withRaw r x)
  raw : GStarRaw e.atoms (withRaw r x) (M.app p₀.book.Inputs h')

theorem Control.record (c : Control p₀ h r₀)
    (edge : M.atPair p₀.edges (answered M h r₀) y)
    (reach : M.mem y p₀.reach)
    (lt : M.mem (M.app p₀.score y) (M.app p₀.score (answered M h r₀))) :
    ∃ x h', y = ready M h' ∧ Recorded p₀ h r₀ x h' := by
  obtain ⟨x,s,m,hh,eq,raw,len,sub,top,r⟩ := p₀.scheme.finish c.actual edge
    (p₀.scheme.policies.exactG.1 _ reach)
  have b : M.mem x e.atoms.X := m
  rw [e.bx] at b
  subst y
  exact ⟨x,s,rfl,c,b,hh,raw,reach,lt,len,sub,top,r⟩

theorem Control.odd (c : Control p₀ h r₀) (kw : M.mem k M.omega)
    (odd : r₀.n = M.succ (M.app Clock k)) :
    ∃ x h', M.app p₀.first (answered M h r₀) = ready M h' ∧ Recorded p₀ h r₀ x h' := by
  have eq := c.act.date.symm.trans odd
  have turn := p₀.scheme.graph.odd p₀.scheme.clk kw c.accepted
    (eq ▸ (p₀.scheme.mount.len.2 _ c.act.hist).2)
  obtain ⟨m,step,drop⟩ := p₀.scheme.policies.open_answer c.reached turn
  exact c.record step m drop

theorem Recorded.decrease (r : Recorded p₀ h r₀ x h') :
    M.mem (M.app p₀.score (ready M h')) (M.app p₀.score (ready M h)) := by
  have ranks := p₀.scheme.policies.ranked
  have ord := ord_mem ranks.1 (ranks.2.2.1.map.2 _ r.control.act.active).1
  exact ord.1 _ (ord.1 _ r.control.act.decrease _ r.control.drop) _ r.drop

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
