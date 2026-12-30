import IU13BMountPolicyCodeLowerImage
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

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

theorem Materials.named_true (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (id : M.mem i δ)
    (am : M.Map a M.omega (M.app Tower β)) (lang : LanguageRow a₀ q i C)
    (sat : typeTruth M C (M.app a₀.sats β) a B) :
    ∃ c m l, M.mem (M.ordered c m) C ∧ M.mem (M.ordered c m) B ∧ M.atPair m l i := by
  have bθ := below_top (below_le a₀.ord bt (at_top _ _))
  have tr := a₀.lev.trans a₀.ord bθ
  have inc : M.sub (M.app W δ) (M.app Tower β) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bθ db
  have low := a₀.ev _ _ bθ (a₀.satMap.2 _ bθ).2
  have ir := a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ id
  obtain ⟨nm,_,_⟩ := dictionary a₀.addr a₀.finite a₀.gl (a₀.pool _ ir)
  obtain ⟨idx,ident⟩ := identity_exists M
  have rows := frozen_compiler_rows a₀.sy ident a₀.rawFree tr
    (tr _ (inc _ (parse_raw_rank a₀.inc a₀.stages a₀.sy))) a₀.prod nm
    (fun _ _ h => h.elim (fun r => (name_read.mp r).2.symm ▸ inc _ ir)
      (fun r => ((a₀.gl _ _).mp r).2.symm ▸ a₀.lev.ordinals a₀.ord bθ _ db)) a₀.dec low
  obtain ⟨_,⟨c,cr,rfl,dep⟩,truth⟩ := Rule5.Frame.finish (q := q) rows
    (emit_imp rows (emit_bot rows) (emit_bot rows)) (fun _ _ h => h.elim False.elim False.elim)
  let m := Rule5.HistoryMark.names M (M.app a₀.enc M.empty) i
  have h : M.mem (M.ordered c m) C := by
    refine (lang _).mpr ⟨⟨(a₀.prod _).mpr ⟨c,m,cr,nm,rfl⟩,c,m,rfl,
      fun _ _ hit => .inr (name_read.mp hit).2⟩,?_⟩
    intro j f
    obtain ⟨jw,r⟩ := (a₀.lift _ _ cr nm j).mp f
    exact dep j jw r
  exact ⟨c,m,_,h,(sat _).mpr ⟨h,(truth _ am).mpr (fun v => v)⟩,name_read.mpr ⟨rfl,rfl⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
