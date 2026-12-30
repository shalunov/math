import IU13BMountPolicyCodePlugRow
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

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}

theorem PlainRaw.small (raw : PlainRaw a₀ q c) (dd : M.mem d δ) (mi : Inaccessible M d) :
    M.mem c (M.app W d) ∧ M.mem (M.app a₀.enc M.empty) (M.app W d) := by
  obtain ⟨W',lev⟩ := a₀.stages.restrict a₀.inc.1.1 dd
  rw [a₀.stages.agree lev a₀.inc.1.1 (below_top dd) (at_top _ _)]
  have tr := lev.trans mi.1.1 (at_top _ _)
  exact ⟨tr _ (parse_raw_rank mi lev a₀.sy) _ raw.1,
    tr _ (Rule5.rank_omega_mem mi lev) _ (a₀.addr.enc.2 _ M.laws.infinity.1.1).1⟩

theorem Staged.column (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (raw : PlainRaw a₁ (M.succ r₁.k) p) (kd : M.mem K (M.app W d)) (wr : M.mem w (M.app W ρ))
    (small : M.mem y (M.power (M.app W α)))
    (read : ReadsUntil a₁ νH (M.succ r₁.k) ρ a C₀ y x J f') :
    ∃ R, Column M e₁.atoms.types p (M.app a₁.enc M.empty) K y R ∧
      M.mem R (M.app V μ) ∧
      (M.mem w (M.app f' R) ↔ M.atPair (M.app a₁.sats νH) (fitted a₁ p K w) a) := by
  have env := stage.held
  obtain ⟨P,reg⟩ := env.original.region cf dt ad
  obtain ⟨R,col⟩ := make_column M e₁.atoms.types p (M.app a₁.enc M.empty) K y
  have sv := env.lev.trans env.cf.1.1 (at_top _ _)
  have rx := env.includes _ (reg.inside a₁ (fun v vr => e₁.sub _ ((col v).mp vr).1))
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  have low z (h : M.mem z (M.app W d)) := env.includes _
    (reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) dd _ h))
  have yx := env.includes _ (reg.src.trans _ reg.rank _
    ((reg.lev.2 _ (at_top _ _) _).mpr ⟨α,ad,(M.laws.power_spec _ _).mp small⟩))
  obtain ⟨pd,zd⟩ := raw.small dd reg.strong
  have eq := col.image env.arrow sv env.trans (env.includes _ (reg.inside a₁ e₁.sub))
    (low _ pd) (low _ zd) (low _ kd) yx rx
  rw [env.fixed reg pd,env.fixed reg zd,env.fixed reg kd] at eq
  obtain ⟨t,L,lt,lang,pl⟩ := raw.locate reg.small reg.reg
    (reg.lev.mono reg.inc.1.1 (below_top reg.small) reg.past _ kd) wr
  exact ⟨R,col,rx,(eq w).trans ((and_iff_right stage.entry.1).trans (read.2 t lt L lang _ pl).1.symm)⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
