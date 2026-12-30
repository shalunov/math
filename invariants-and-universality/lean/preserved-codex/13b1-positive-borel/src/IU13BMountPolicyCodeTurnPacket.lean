import IU13BMountPolicyCodeTurn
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

theorem Turn.packet (a : Turn p₀ hist r₀) (wood : Woodin M δ) (seven : RuleSeven e)
    (agree : AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (vm : M.Map X r₀.k Γ)
    (row : Realized M M.empty M.omega Tower a₀.sats e.lang e.payload Tree r₀.k X r₀.u νL) :
    ∃ d x τ w g h, M.atPair e.atoms.domain r₀.u d ∧
      M.mem (M.ordered (M.ordered r₀.s r₀.t) X) Tree ∧
      OddComparison e νH r₀.k X r₀.s r₀.t r₀.u d x τ w g h ∧
      MovesAt a₀ νH d (M.succ r₀.k) g := by
  obtain ⟨_,kw,tm,ut,ua,el,_,sm,_,node,⟨d,ud,_⟩,_⟩ := a.legal
  rw [e.bx] at sm
  obtain ⟨f,fm,tu,tru⟩ := e.read_entry row
  have hit := ((e.current kw sm tm a₀.anchor a₀.high fm tru).mp node).2
  have test := (Current.node_iff vm fm tu).mp hit
  obtain ⟨x,τ,w,g,h,c⟩ := e.issue_odd wood seven agree present p₀.guard.gap p₀.guard.bound tree empty
    kw sm tm vm test ut el ud ua row
  exact ⟨d,x,τ,w,g,h,ud,test,c,a.actual _ _ _ ud (M.laws.infinity.1.2 _ kw) ua c.upperMap c.upperTruth⟩

theorem OddComparison.above_reply
    (c : OddComparison e νH k X s t u d x τ w g h)
    (wood : Woodin M δ) (bt : M.mem (M.succ νH) (M.succ θ)) (dh : M.mem δ νH)
    (moves : MovesAt a₀ νH d (M.succ k) g) (zd : M.mem z δ) :
    ∃ i α E l p, M.mem z i ∧ M.mem τ i ∧ Inaccessible M i ∧
      M.mem w (M.app W i) ∧ M.mem (M.app e.payload w) (M.app W i) ∧
      Extracted a₀ νH g (M.succ k) d i α E l p := by
  obtain ⟨r,rd,rs⟩ := (a₀.stages.2 _ (at_top _ _) _).mp (e.sub w c.ready)
  obtain ⟨b,bd,tb,rb⟩ := IU13B1.Dom.above_both a₀.inc c.small rd
  obtain ⟨b',bd',bb,zb⟩ := IU13B1.Dom.above_both a₀.inc bd zd
  obtain ⟨i,bi,id,ina,_⟩ := native_actual_cofinal_woodin_bank wood a₀.stages
    (show M.sub M.empty (M.app W δ) from fun _ m => (M.laws.empty_spec _ m).elim) bd'
  have base := ina.1.1.1 _ bi _ bb
  have wi := (a₀.stages.2 _ (below_top id) w).mpr ⟨r,ina.1.1.1 _ base _ rb,rs⟩
  have tr := a₀.stages.trans a₀.inc.1.1 (below_top id)
  have tok := wi
  rw [c.issued] at tok
  have py := (Current.fields tr (Current.fields tr tok).2).2
  obtain ⟨α,E,l,p,real⟩ := moves.extract bt dh id
  exact ⟨i,α,E,l,p,ina.1.1.1 _ bi _ zb,ina.1.1.1 _ base _ tb,ina,wi,py,real⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
