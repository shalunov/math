import IU13BMountPolicyCodeStamped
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

/-- At a prescribed small domain the actual impredicative truth cut is
a member of the original rank, even with the unbounded pool of names. -/
theorem Equipped.at_domain (wood : Woodin M δ) (dd : M.mem d δ)
    (qw : M.mem q M.omega) (Sat g : M.obj) :
    ∃ w, M.mem w e.atoms.types ∧ M.atPair e.atoms.domain w d ∧
      M.atPair e.atoms.arity w (M.succ q) ∧ w = Rule5.token M d q (M.app e.payload w) ∧
      typeTruth M (M.app e.lang w) Sat g (M.app e.payload w) := by
  obtain ⟨L,lm,full⟩ := Rule5.original_rank_languages a₀.stages a₀.codes
  obtain ⟨P,p⟩ := M.cartesian a₀.codes δ
  obtain ⟨B,_,bm,_,truth,_⟩ := Rule5.actual_rank_type_bank (S := Sat) (a := g) lm p
  have rawδ := parse_raw_rank a₀.inc a₀.stages a₀.sy
  obtain ⟨r,rd,rs⟩ := (a₀.stages.2 _ (at_top _ _) _).mp rawδ
  obtain ⟨l,ld,dl,rl⟩ := IU13B1.Dom.above_both a₀.inc dd rd
  obtain ⟨α,la,ad,ina,_⟩ := native_actual_cofinal_woodin_bank wood a₀.stages
    (show M.sub M.empty (M.app W δ) from fun _ h => (M.laws.empty_spec _ h).elim) ld
  have bounded : M.sub a₀.rawStock (M.app W α) :=
    fun _ h => a₀.stages.mono a₀.inc.1.1 (below_top ad) (ina.1.1.1 _ la _ rl) _ (rs _ h)
  obtain ⟨_,small⟩ := Rule5.full_row_custody ina a₀.stages a₀.inc.1.1 ad (ina.1.1.1 _ la _ dl)
    bounded a₀.prod (a₀.finite.bound a₀.addr.enc) (full _ dd) (truth _ dd)
  have bound (b : M.obj) (sb : M.sub b (M.app B d)) :
      M.mem (Rule5.token M d q b) (M.app W δ) := by
    have step := Rule5.inaccessible_no_last_rank a₀.inc
    have ord := a₀.stages.ordinals a₀.inc.1.1 (at_top _ _)
    have ar := ord _ (a₀.inc.1.1.1 _ a₀.inc.2.1 _ (M.laws.infinity.1.2 _ qw))
    exact Rule5.rank_limit_closed_ordered a₀.stages a₀.inc.1.1 step (ord _ dd)
      (Rule5.rank_limit_closed_ordered a₀.stages a₀.inc.1.1 step ar (Rule5.rank_subset_mem a₀.stages small sb))
  have lang : ∀ u i m, M.mem u e.atoms.types → M.atPair e.atoms.domain u i →
      M.atPair e.atoms.arity u m → ∀ t, M.mem t (M.app e.lang u) ↔
        M.mem t (M.app L i) ∧ Rule5FreeInPrefix M a₀.free t m := by
    intro u i m ut ui ar t
    rw [full _ (pair_domain e.dm ui).2]
    exact e.langs _ _ _ ut ui ar t
  obtain ⟨w,wt,wd,wa,_,eq,_,row,_⟩ :=
    Rule5.selected_bank_token e.tokens e.pm e.lm lang bm dd qw (truth _ dd) bound
  exact ⟨w,wt,wd,wa,eq,row⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
