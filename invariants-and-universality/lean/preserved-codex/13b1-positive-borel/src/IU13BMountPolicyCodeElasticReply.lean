import IU13BMountPolicyCodeShorten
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

theorem Equipped.whole_token (wt : M.mem w e.atoms.types)
    (wa : M.atPair e.atoms.arity w q)
    (old : typeTruth M (M.app e.lang w) Sat g (M.app e.payload w))
    (tests : Rule5Tests M a₀.free q (M.app e.lang w) Sat g a₀.largest a₀.inside a₀.inacc a₀.stretch) :
    Rule5ElasticToken M e.payload e.atoms.arity a₀.largest a₀.inside a₀.inacc a₀.stretch w := by
  obtain ⟨⟨p,a,pc,_,pt⟩,⟨i,b,ic,_,it⟩,⟨r,c,rc,_,rt⟩,⟨s,d,sc,_,st⟩⟩ := tests
  exact ⟨_,_,p,i,r,s,(e.pm.2 _ wt).2,wa,a,(old _).mpr ⟨pc,pt⟩,b,(old _).mpr ⟨ic,it⟩,
    c,(old _).mpr ⟨rc,rt⟩,d,(old _).mpr ⟨sc,st⟩⟩

theorem Equipped.elastic_reply (wood : Woodin M δ) (scope : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (kept : ∀ i, M.mem i (M.succ q) → M.mem (M.app g i) (M.app Tower β))
    (zd : M.mem z δ) :
    ∃ τ w, M.mem z τ ∧ M.mem τ δ ∧ Inaccessible M τ ∧
      M.mem w e.atoms.types ∧ M.atPair e.atoms.domain w τ ∧ M.atPair e.atoms.arity w (M.succ q) ∧
      w = Rule5.token M τ q (M.app e.payload w) ∧
      Rule5ElasticToken M e.payload e.atoms.arity a₀.largest a₀.inside a₀.inacc a₀.stretch w ∧
      typeTruth M (M.app e.lang w) (M.app a₀.sats (M.succ β)) g (M.app e.payload w) := by
  have sw := M.laws.infinity.1.2 _ qw
  obtain ⟨τ,u,zt,td,ha,ut,ud,ua,el,trueU⟩ := e.cofinal wood scope db sw gm kept zd
  obtain ⟨w,wt,wd,wa,eq,trueW⟩ := e.at_domain wood td qw (M.app a₀.sats (M.succ β)) g
  refine ⟨τ,w,zt,td,ha,wt,wd,wa,eq,e.whole_token wt wa trueW ?_,trueW⟩
  have same p (pf : Rule5FreeInPrefix M a₀.free p (M.succ q)) :
      M.mem p (M.app e.lang u) ↔ M.mem p (M.app e.lang w) := by
    rw [e.langs _ _ _ ut ud ua,e.langs _ _ _ wt wd wa]
    exact ⟨fun a => ⟨a.1,pf⟩,fun a => ⟨a.1,fun _ h => below_top (pf _ h)⟩⟩
  exact (Rule5.tests_restrict same).mp ((rule5_selected_elastic_iff e.dcp e.ar ut sw ua trueU).mp el)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
