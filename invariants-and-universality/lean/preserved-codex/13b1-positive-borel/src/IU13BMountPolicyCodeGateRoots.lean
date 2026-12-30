import IU13BMountPolicyCodeCoherent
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

variable (gate : Gate e νH E)
include gate

theorem Gate.issue (wood : Woodin M δ) (bt : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (kept : ∀ i, M.mem i q → M.mem (M.app g i) (M.app Tower β)) (zd : M.mem z δ) :
    ∃ d u, M.mem z d ∧ M.mem d δ ∧ M.mem u e.atoms.types ∧ M.atPair e.atoms.domain u d ∧
      M.atPair e.atoms.arity u (M.succ q) ∧ M.mem u E ∧
      typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u) := by
  obtain ⟨d,u,lt,dd,_,ut,ud,ua,_,truth,el,all,_⟩ := e.certified wood bt db qw gm kept zd
  exact ⟨d,u,lt,dd,ut,ud,ua,(gate.accepts _).mpr ⟨el,all _ gate.bound gate.above⟩,truth⟩

theorem Gate.starts (A : M.obj) (wood : Woodin M δ)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Roots M (OfferedAt e A E) δ := by
  have tree := a₀.lev.mono a₀.ord a₀.anchor (at_top _ _) _ low
  have rank := a₀.lev.ordinals a₀.ord a₀.anchor _ (at_top _ _)
  obtain ⟨g,gm,first,second,_⟩ := Rule5.root_assignment tree rank tree
  have zw := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ zw
  have kept : ∀ i, M.mem i M.one → M.mem (M.app g i) (M.app Tower νL) := by
    intro i hi
    have eq := ((M.mem_succ _ _).mp hi).resolve_left (M.laws.empty_spec i)
    rw [eq,map_at gm first]
    exact low
  have sm := Calculus.empty_map M M.two
  have tm := Calculus.empty_map M M.omega
  obtain ⟨ζ,zd,cut⟩ := e.threshold zw sm tm
  intro x xd
  obtain ⟨l,ld,zl,xl⟩ := IU13B1.Dom.above_both a₀.inc zd xd
  obtain ⟨τ,u,lt,td,ut,ud,ua,el,truth⟩ := gate.issue wood a₀.anchor a₀.high ow gm kept ld
  have ot := ord_mem a₀.inc.1.1 td
  obtain ⟨_,rm⟩ := a₀.lev.1
  refine ⟨τ,u,ot.1 _ lt _ xl,td,ut,ud,ua,el,(e.root _).mpr
    ⟨ut,_,_,_,_,_,g,rfl,(rm.2 _ a₀.anchor).2,(a₀.satMap.2 _ a₀.anchor).2,
      (e.lm.2 _ ut).2,(e.pm.2 _ ut).2,ua,gm,first,second,truth⟩,?_⟩
  exact (e.current zw sm tm a₀.anchor a₀.high gm truth).mpr
    ⟨cut _ _ (ot.1 _ lt _ zl) ut ud _ ua (fun _ h => below_top h),
     (blank_test gm).mpr (by rw [map_at gm first]; exact empty)⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
