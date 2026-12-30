import IU13BMountPolicyCodeEnvelope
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

variable (env : Envelope a₁ α ρ d T j f U μ V P' f')

include reg env
theorem Envelope.holds (cf : M.Cofinality θ θ)
    (entered : Entered e₁ f τ q w) : Entered e₁ f' τ q w := by
  obtain ⟨_,_,types,dom,ar,pay,_⟩ := reg.tables e₁ cf
  unfold Entered
  rw [←env.eq _ types,←env.eq _ dom,←env.eq _ ar,←env.eq _ pay]
  exact entered

theorem Envelope.fixed (xd : M.mem x (M.app W d)) : M.app f' x = x := by
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  have xx := reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) dd _ xd)
  exact (env.eq _ xx).symm.trans (reg.fixed _ xd)

theorem Envelope.natural (nw : M.mem n M.omega) : M.app f' n = n := by
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  exact env.fixed reg (reg.lev.ordinals reg.inc.1.1 (below_top dd) _
    (reg.strong.1.1.1 _ reg.strong.2.1 _ nw))

theorem Envelope.plain (plain : Plain M a₁.rawStock a₁.free M.empty q p) : M.app f' p = p := by
  obtain ⟨⟨c,cr,rfl⟩,_⟩ := plain
  apply env.fixed reg
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  obtain ⟨W',lev⟩ := reg.lev.restrict reg.inc.1.1 dd
  rw [reg.lev.agree lev reg.inc.1.1 (below_top dd) (at_top _ _)]
  have tr := lev.trans reg.strong.1.1 (at_top _ _)
  exact Rule5.rank_limit_closed_ordered lev reg.strong.1.1 (inaccessible_no_last_rank reg.strong)
    (tr _ (parse_raw_rank reg.strong lev a₁.sy) _ cr)
    (tr _ (Rule5.rank_omega_mem reg.strong lev) _ M.laws.infinity.1.1)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
