import IU13BMountPolicyCodeFullStretch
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

theorem Equipped.strong_reply (wood : Woodin M δ) (scope : M.mem (M.succ β) (M.succ θ))
    (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (kept : ∀ i, M.mem i (M.succ q) → M.mem (M.app g i) (M.app Tower β))
    (zd : M.mem z δ) :
    ∃ τ w, M.mem z τ ∧ M.mem τ δ ∧ Inaccessible M τ ∧
      M.mem w e.atoms.types ∧ M.atPair e.atoms.domain w τ ∧ M.atPair e.atoms.arity w (M.succ q) ∧
      w = Rule5.token M τ q (M.app e.payload w) ∧ ElasticAt e w ∧
      typeTruth M (M.app e.lang w) (M.app a₀.sats (M.succ β)) g (M.app e.payload w) ∧
      FullStretch e w τ (M.succ q) ∧ BankIssue a₀ β g (M.succ q) τ := by
  have sw := M.laws.infinity.1.2 _ qw
  obtain ⟨r,rd,ok⟩ := Rule5.compiler_cutoff a₀.inc a₀.stages zd a₀.parδ a₀.varδ a₀.encδ
  obtain ⟨τ,u,rt,td,ina,ut,ud,ua,_,truth,el,all,bank⟩ := e.certified wood scope db sw gm kept rd
  obtain ⟨zt,pd,vd,ed⟩ := ok τ td rt
  obtain ⟨w,wt,wd,wa,token,cut,tw⟩ := e.short_type wood ut ud ua qw truth
  have moves := all _ scope db τ _ _ ud sw ua gm truth
  exact ⟨τ,w,zt,td,ina,wt,wd,wa,token,e.elastic_short ut el qw ua truth wt wa cut,tw,
    e.full_stretch scope db ina sw wt wd wa pd vd ed gm tw moves,bank⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
