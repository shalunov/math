import IU13BMountPolicyCodeThreshold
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

set_option maxHeartbeats 85000000
theorem Equipped.cofinal (wood : Woodin M δ) (scope : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (kept : ∀ i, M.mem i q → M.mem (M.app g i) (M.app Tower β))
    (zd : M.mem z δ) :
    ∃ τ u, M.mem z τ ∧ M.mem τ δ ∧ Inaccessible M τ ∧
      M.mem u e.atoms.types ∧ M.atPair e.atoms.domain u τ ∧ M.atPair e.atoms.arity u (M.succ q) ∧
      M.mem u e.atoms.elastic ∧
      typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u) := by
  obtain ⟨book,mnt⟩ := actual_book e.atoms M.empty e.pm e.auth
  have hh := (mnt.histories (M.ordered M.empty M.empty)).mpr
    ⟨_,_,M.laws.infinity.1.1,Calculus.empty_map M _,rfl⟩
  obtain ⟨_,_,sm,_,_,prev,_⟩ := mnt.reads _ hh
  have bθ := below_le a₀.ord scope (at_top _ _)
  have wb := (ord_mem a₀.ord bθ).1 _ db _ wood.1.2.1
  obtain ⟨_,incl,_,nat⟩ := native_moving_scope_bounds a₀.ord a₀.lev scope wb
  have zl := nat _ M.laws.infinity.1.1
  obtain ⟨a,cutA,_,_⟩ := native_moving_dcp_assignment (M.omega_ord.1 _ qw) gm zl (incl _ zl) kept
  have incδ : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (a₀.ord.1 _ bθ _ db)) (at_top _ _)]
    exact a₀.lev.mono a₀.ord scope (below_top db)
  have names := a₀.finite.bound a₀.addr.enc
  have rawδ := parse_raw_rank a₀.inc a₀.stages a₀.sy
  obtain ⟨L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,_,bb,full,truth,sub,pr,pc,_,_,agree,
    small,_,lowTruth,rows,_,tags,_,choose⟩ :=
    Rule5.cofinal_lower_history (M.app a₀.sats (M.succ β)) g (M.app a₀.sats β) a
      wood a₀.stages rawδ a₀.prod names mnt.len hh e.dm sm prev
      (a₀.inc.1.1.1 _ a₀.inc.2.1 _ M.laws.infinity.1.1) a₀.lift qw
  obtain ⟨ξ,xd,boundary⟩ := Rule5.compiler_cutoff a₀.inc a₀.stages zd a₀.parδ a₀.varδ a₀.encδ
  obtain ⟨r,rd,rs⟩ := (a₀.stages.2 _ (at_top _ _) _).mp rawδ
  obtain ⟨l,ld,xl,rl⟩ := IU13B1.Dom.above_both a₀.inc xd rd
  obtain ⟨τ,_,lt,td,ht,_,_,_,_,_,_,_,bound,_,_,_,supports⟩ := choose l ld
  have ot := ord_mem a₀.inc.1.1 td
  obtain ⟨zt,part,vart,enct⟩ := boundary _ td (ot.1 _ lt _ xl)
  have rawLow : M.sub a₀.rawStock (M.app W τ) :=
    fun _ h => a₀.stages.mono a₀.inc.1.1 (below_top td) (ot.1 _ lt _ rl) _ (rs _ h)
  have language : ∀ u d m, M.mem u e.atoms.types → M.atPair e.atoms.domain u d →
      M.atPair e.atoms.arity u m → ∀ p, M.mem p (M.app e.lang u) ↔
        M.mem p (M.app L d) ∧ Rule5FreeInPrefix M a₀.free p m := by
    intro u d m ut ud ua p
    rw [full _ (pair_domain e.dm ud).2]
    exact e.langs _ _ _ ut ud ua p
  obtain ⟨u,ut,ud,ua,_,_,cut,newTruth,_⟩ :=
    Rule5.selected_bank_token e.tokens e.pm e.lm language bb td qw (truth _ td) bound
  have widen p (pf : Rule5FreeInPrefix M a₀.free p q) : Rule5FreeInPrefix M a₀.free p (M.succ q) :=
    fun _ h => below_top (pf _ h)
  have same p (pf : Rule5FreeInPrefix M a₀.free p q) :
      M.mem p (M.app e.lang u) ↔ M.mem p (M.app Lq τ) := by
    rw [language _ _ _ ut ud ua,(agree _ td).1]
    exact ⟨fun h => ⟨h.1,pf⟩,fun h => ⟨h.1,widen _ pf⟩⟩
  have short p : M.mem p (M.app Bq τ) ↔ M.mem p (M.app e.payload u) ∧ Rule5FreeInPrefix M a₀.free p q := by
    rw [(agree _ td).2,cut]
    exact ⟨fun h => ⟨⟨h.1,widen _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have derived : ∀ i, M.mem i δ → ∃ α E, M.mem i α ∧ M.mem α δ ∧ M.mem τ α ∧ Inaccessible M α ∧
      M.mem (Rule5.derivedCutoff M α) δ ∧ Strength M δ Signed τ (Rule5.derivedCutoff M α) ∧
      Rule5.DerivedLowerAt M (M.app Tower (M.succ β)) δ W θ τ i α Signed Lq Lower E := by
    intro i id
    obtain ⟨α,ia,ad,ta,ha,cd,st⟩ := supports i id
    obtain ⟨E,test⟩ := Rule5.derive_moving_lower a₀.inc a₀.stages a₀.ord a₀.lev scope db rfl td
      rawLow sub pr names full pc (fun _ h => (agree _ h).1) lowTruth rows tags ia ad ta ha cd st
    exact ⟨α,E,ia,ad,ta,ha,cd,st,test⟩
  have lo := a₀.ev _ _ (below_top bθ) (a₀.satMap.2 _ (below_top bθ)).2
  obtain ⟨_,_,tests,_⟩ := uniform_selected_tests a₀.inc a₀.stages a₀.ord a₀.lev scope db ht
    a₀.sy a₀.finite a₀.addr a₀.pool a₀.prod a₀.lift full (fun _ h => (agree _ h).1) qw cutA
    lowTruth a₀.gl a₀.dec lo a₀.rawFree gm derived rfl td part vart enct a₀.anchor a₀.high
    (a₀.satMap.2 _ a₀.anchor).2 (fun _ _ sc _ => a₀.ev _ _ sc) a₀.tables
    (a₀.satMap.2 _ scope).2 (small _ td) short
    (Rule5.native_largest_formula_realized a₀.ord a₀.lev scope)
    (Rule5.native_rank_inaccessible_true a₀.inc a₀.stages incδ)
  exact ⟨τ,u,zt,td,ht,ut,ud,ua,((rule5_selected_elastic_iff e.dcp e.ar ut qw ua newTruth).trans
    (Rule5.tests_restrict same)).mpr tests,newTruth⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
