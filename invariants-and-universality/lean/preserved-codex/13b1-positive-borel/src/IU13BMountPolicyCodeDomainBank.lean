import IU13BMountPolicyCodeMovesAll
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

variable {Worlds νH τ ξ ψ : M.obj}

def BankIssue (a₀ : Materials M δ W θ Tower νL Pool Par) (β g q d : M.obj) :=
  ∃ a L Lq B Signed,
    NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty q g a ∧
    (∀ t, M.mem t δ → ∀ p, M.mem p (M.app L t) ↔ M.mem p a₀.codes ∧
      Rule5.ordinaryFrozenLanguagePair M (M.app W t) t p) ∧
    (∀ t, M.mem t δ → ∀ p, M.mem p (M.app Lq t) ↔
      M.mem p (M.app L t) ∧ Rule5FreeInPrefix M a₀.free p q) ∧
    (∀ t, M.mem t δ → typeTruth M (M.app Lq t) (M.app a₀.sats β) a (M.app B t)) ∧
    M.sub Signed (M.app W δ) ∧ StrongBelow M δ Signed d ∧
    ∀ i, M.mem i δ → ∃ α E, M.mem i α ∧ M.mem α δ ∧ M.mem d α ∧ Inaccessible M α ∧
      M.mem (Rule5.derivedCutoff M α) δ ∧ Strength M δ Signed d (Rule5.derivedCutoff M α) ∧
      Rule5.DerivedLowerAt M (M.app Tower (M.succ β)) δ W θ d i α Signed Lq B E

include e in
theorem Equipped.bank_issue (wood : Woodin M δ) (bt : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (qw : M.mem q M.omega) (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (kept : ∀ i, M.mem i q → M.mem (M.app g i) (M.app Tower β)) (zd : M.mem z δ) :
    ∃ d, M.mem z d ∧ M.mem d δ ∧ Inaccessible M d ∧ M.mem Par (M.app W d) ∧
      M.mem a₀.var (M.app W d) ∧ M.mem a₀.enc (M.app W d) ∧ BankIssue a₀ β g q d := by
  have wo := (ord_mem a₀.ord (below_le a₀.ord bt (at_top _ _))).1 _ db _ a₀.inc.2.1
  obtain ⟨_,incl,_,nats⟩ := native_moving_scope_bounds a₀.ord a₀.lev bt wo
  have ze := nats _ M.laws.infinity.1.1
  obtain ⟨a,cut,_,_⟩ := native_moving_dcp_assignment (M.omega_ord.1 _ qw) gm ze (incl _ ze) kept
  obtain ⟨book,mnt⟩ := actual_book e.atoms M.empty e.pm e.auth
  have hh := (mnt.histories (origin M)).mpr ⟨_,_,M.laws.infinity.1.1,Calculus.empty_map M _,rfl⟩
  obtain ⟨_,_,sm,_,_,prev,_⟩ := mnt.reads _ hh
  have names := a₀.finite.bound a₀.addr.enc
  have rd := parse_raw_rank a₀.inc a₀.stages a₀.sy
  obtain ⟨L,_,R,P,Lq,_,B,Truth,Cut,Signed,_,_,full,_,sub,pr,pc,_,_,agree,
    _,_,lo,rows,_,tags,ss,choose⟩ :=
    Rule5.cofinal_lower_history (M.app a₀.sats (M.succ β)) g (M.app a₀.sats β) a
      wood a₀.stages rd a₀.prod names mnt.len hh e.dm sm prev
      (a₀.inc.1.1.1 _ a₀.inc.2.1 _ M.laws.infinity.1.1) a₀.lift qw
  obtain ⟨r,rδ,rs⟩ := (a₀.stages.2 _ (at_top _ _) _).mp rd
  obtain ⟨l,ld,zl,rl⟩ := IU13B1.Dom.above_both a₀.inc zd rδ
  obtain ⟨ξ,xd,boundary⟩ := Rule5.compiler_cutoff a₀.inc a₀.stages ld a₀.parδ a₀.varδ a₀.encδ
  obtain ⟨d,_,xd',dd,ina,strong,_,_,_,_,_,_,_,_,_,_,supports⟩ := choose ξ xd
  obtain ⟨lt,pd,vd,ed⟩ := boundary _ dd xd'
  have raw : M.sub a₀.rawStock (M.app W d) :=
    fun _ h => a₀.stages.mono a₀.inc.1.1 (below_top dd) (ina.1.1.1 _ lt _ rl) _ (rs _ h)
  refine ⟨d,ina.1.1.1 _ lt _ zl,dd,ina,pd,vd,ed,a,L,Lq,B,Signed,cut,full,fun _ h => (agree _ h).1,
    lo,ss,strong,?_⟩
  intro i id
  obtain ⟨α,ia,ad,da,ha,cd,st⟩ := supports i id
  obtain ⟨E,test⟩ := Rule5.derive_moving_lower a₀.inc a₀.stages a₀.ord a₀.lev bt db rfl dd
    raw sub pr names full pc (fun _ h => (agree _ h).1) lo rows tags ia ad da ha cd st
  exact ⟨α,E,ia,ad,da,ha,cd,st,test⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
