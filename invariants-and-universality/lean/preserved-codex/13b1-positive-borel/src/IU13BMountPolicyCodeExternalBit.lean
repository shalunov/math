import IU13BMountPolicyCodeRecorded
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

theorem Control.even (c : Control p₀ h r₀) (kw : M.mem k M.omega)
    (even : r₀.n = M.app Clock k) (xb : M.mem x M.two) :
    ∃ h', Recorded p₀ h r₀ x h' := by
  have q := p₀.scheme
  have eq := c.act.date.symm.trans even
  have notTurn := q.graph.even q.clk kw c.accepted q.mount.len
    (eq ▸ (q.mount.len.2 _ c.act.hist).2)
  have bit : M.mem x e.atoms.X := by rw [e.bx]; exact xb
  have input := (q.data.pairs _).mpr ⟨_,_,c.accepted,bit,rfl⟩
  obtain ⟨hh,raw⟩ := q.data.action.2 _ input
  have yp := (q.graph.history hh).1
  have step := (q.graph.third c.accepted yp).mpr ⟨x,_,rfl,raw⟩
  obtain ⟨m,drop⟩ := q.policies.open_other c.reached notTurn yp step
  obtain ⟨y,s,eq',record⟩ := c.record step m drop
  have entered := q.mount.replace (q.ranked c.actual).2.1 bit
  have real := q.data.rawRead _ _ x c.act.hist c.accepted bit entered
  have read := (q.data.appendRead _ _ c.act.hist entered).2.2
  rw [←real,←c.act.date,(ordered_inj (M := M) eq').2] at read
  have xy : y = x := congrArg GStarRound.x (packet_inj (record.stamp.symm.trans read))
  exact ⟨s,xy ▸ record⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
