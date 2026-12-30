import IU13BMountPolicyCodeRetained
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

variable {v : M.obj}
theorem OddComparison.renew (cmp : OddComparison e νH k X s t u d x τ w g h)
    (wood : Woodin M δ) (seven : RuleSeven e) (gap : M.mem (M.succ (triple M νL)) νH)
    (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (kw : M.mem k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree) (zd : M.mem z δ) :
    ∃ ξ v, M.mem z ξ ∧ M.mem τ ξ ∧ M.sub (M.app e.payload w) (M.app e.payload v) ∧
      OddComparison e νH k X s t u d x ξ v g h ∧
      FullStretch e v ξ (M.succ (M.succ k)) ∧
      BankIssue a₀ (M.succ (M.succ νL)) h (M.succ (M.succ k)) ξ := by
  have lt := (ordinal_le a₀.ord ht).1 _ (below_top gap) _ (at_top _ _)
  have bt := below_top (below_le a₀.ord ht lt)
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨r,rd,zr,rt⟩ := IU13B1.Dom.above_both a₀.inc zd cmp.small
  obtain ⟨ξ,v,rx,xd,inc,vt,vd,va,tok,el,truth,full,bank⟩ :=
    e.strong_reply wood bt (below_top (below_top a₀.high)) sw cmp.lowerMap
      (cmp.retained gap ht tree kw vm node) rd
  have tx := inc.1.1.1 _ rx _ rt
  have dx := inc.1.1.1 _ tx _ cmp.jump
  have sub := e.enlarge cmp.ready vt cmp.dom vd cmp.arity va tx cmp.lowerTruth truth
  have mark {a b} (hit : e.atoms.node w a b) : e.atoms.node v a b := by
    obtain ⟨p,pair,mem⟩ := (e.auth _ _ _).mp hit
    exact (e.auth _ _ _).mpr ⟨p,pair,sub _ mem⟩
  obtain ⟨hi,cap⟩ := e.canonical seven vt va kw bt a₀.high tree cmp.lowerMap cmp.lowerTuple truth
  have edge := e.exceeds_cut cmp.shortMem vt cmp.shortArity va cmp.shortDom vd dx kw vm gap ht
    cmp.upperMap cmp.upperTuple cmp.shortTruth cmp.lowerMap cmp.lowerTuple truth
  exact ⟨ξ,v,inc.1.1.1 _ rx _ zr,tx,sub,⟨cmp.shortMem,cmp.shortDom,cmp.shortArity,cmp.shortToken,
    cmp.cut,cmp.shortElastic,cmp.upperMap,cmp.upperTuple,cmp.upperTruth,cmp.shortTruth,
    dx,xd,inc,vt,vd,va,tok,el,cmp.lowerMap,cmp.lowerTuple,truth,hi,cap,
    mark cmp.root,mark cmp.current,edge⟩,full,bank⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
