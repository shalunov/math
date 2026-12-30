import IU13BMountPolicyCodeCanonical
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

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {η bank : M.obj}

theorem Equipped.odd_row (wood : Woodin M δ) (seven : RuleSeven e)
    (ht : M.mem (triple M β) (M.succ θ)) (db : M.mem δ β)
    (tree : M.mem Tree (M.app Tower β)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree)
    (zd : M.mem z δ) :
    ∃ τ w g, M.mem z τ ∧ M.mem τ δ ∧ Inaccessible M τ ∧
      M.mem w e.atoms.types ∧ M.atPair e.atoms.domain w τ ∧ M.atPair e.atoms.arity w (M.succ (M.succ k)) ∧
      w = Rule5.token M τ (M.succ k) (M.app e.payload w) ∧
      Rule5ElasticToken M e.payload e.atoms.arity a₀.largest a₀.inside a₀.inacc a₀.stretch w ∧
      M.Map g M.omega (M.app Tower (triple M β)) ∧ NativeRule6Tuple M Tree X k β g ∧
      typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M β)) g (M.app e.payload w) ∧
      M.atPair e.atoms.high w (M.succ k) ∧ M.atPair e.atoms.cap w (M.succ k) ∧
      e.atoms.node w M.empty M.empty ∧ e.atoms.node w s t := by
  have lt := below_top (below_le a₀.ord ht (at_top _ _))
  have bp := below_top (at_top M β)
  have up := a₀.lev.mono a₀.ord lt bp _ tree
  have tr := a₀.lev.trans a₀.ord lt
  have vx := (Current.fields tr (tr _ up _ node)).2
  have bet := a₀.lev.ordinals a₀.ord lt _ bp
  obtain ⟨g,gm,tu,_⟩ := native_rule6_assignment_with_padding kw vm (fun _ i => i) up
    (fun i ik => tr _ vx _ (vm.2 _ ik).2) bet up
  have fm : M.Map g M.omega (M.app Tower (triple M β)) :=
    ⟨gm.1,fun _ h => ⟨a₀.lev.mono a₀.ord ht (at_top _ _) _ (gm.2 _ h).1,(gm.2 _ h).2⟩⟩
  have zw := M.laws.infinity.1.1
  have zs := Calculus.empty_map M M.two
  have zt := Calculus.empty_map M M.omega
  obtain ⟨a,ad,root⟩ := e.threshold zw zs zt
  obtain ⟨b,bd,nxt⟩ := e.threshold kw sm tm
  obtain ⟨r,rd,ar,br⟩ := IU13B1.Dom.above_both a₀.inc ad bd
  obtain ⟨l,ld,rl,zl⟩ := IU13B1.Dom.above_both a₀.inc rd zd
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  obtain ⟨τ,w,ll,td,inc,wt,wd,wa,wid,elastic,truth⟩ :=
    e.elastic_reply wood ht (below_top (below_top db)) sw fm
      (fun _ h => (gm.2 _ (M.omega_ord.1 _ dw _ h)).1) ld
  have tc := inc.1.1.1
  have rt := tc _ ll _ rl
  obtain ⟨hi,cap⟩ := e.canonical seven wt wa kw ht db tree fm tu truth
  refine ⟨τ,w,g,tc _ ll _ zl,td,inc,wt,wd,wa,wid,elastic,fm,tu,truth,hi,cap,?_,?_⟩
  · apply (e.current zw zs zt ht (below_top (below_top db)) fm truth).mpr
    have one : M.sub M.one (M.succ (M.succ k)) := by
      intro i h
      have eq := ((M.mem_succ _ _).mp h).resolve_left (M.laws.empty_spec i)
      exact eq.symm ▸ below_top (zero_successor kw)
    exact ⟨root _ _ (tc _ rt _ ar) wt wd _ wa one,
      (blank_test fm).mpr (by rw [map_at fm tu.1]; exact empty)⟩
  apply (e.current kw sm tm ht (below_top (below_top db)) fm truth).mpr
  exact ⟨nxt _ _ (tc _ rt _ br) wt wd _ wa (fun _ h => below_top h),
    (Current.node_iff vm fm tu).mpr node⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
