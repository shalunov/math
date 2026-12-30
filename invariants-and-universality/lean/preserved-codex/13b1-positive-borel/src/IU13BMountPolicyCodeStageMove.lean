import IU13BMountPolicyCodeStaged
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

theorem Raised.stage (raised : Raised a₁ α ρ d T j f) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (ad : M.mem α δ) (tr : M.mem τ ρ)
    (wr : M.mem w (M.app W ρ)) (pr : M.mem (M.app e₁.payload w) (M.app W ρ))
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (kw : M.mem r₁.k M.omega) (seven : RuleSeven e₁) (U : M.obj) :
    ∃ μ V P' f', Staged e₁ U α ρ d T j f μ V P' f' τ w r₁ := by
  obtain ⟨P,reg⟩ := raised.region cf dt ad
  obtain ⟨μ,V,P',f',env⟩ := raised.enclose cf dt ad (packArena e₁ U)
  have trans := env.lev.trans env.cf.1.1 (at_top _ _)
  have kept := env.keeps
  unfold packArena at kept
  obtain ⟨ux,t₀⟩ := ordered_parts trans kept
  obtain ⟨core,rest⟩ := ordered_parts trans t₀
  obtain ⟨cx,mx⟩ := ordered_parts trans core
  obtain ⟨hx,cap⟩ := ordered_parts trans (ordered_parts trans rest).1
  have qw := M.laws.infinity.1.2 _ kw
  have entry := reg.enter cf tr qw cmp.ready wr cmp.issued
  obtain ⟨high,upper⟩ := env.seven reg cf entry seven pr qw cmp.ready hx cap cmp.high cmp.cap
  have dx := reg.src.trans _ reg.rank _
    (reg.lev.ordinals reg.inc.1.1 (at_top _ _) _ (reg.inc.1.1.1 _ reg.small _ reg.past))
  have tj : M.mem τ (M.app f' d) := by
    rw [←env.eq _ dx]
    exact reg.moves _ tr
  exact ⟨μ,V,P',f',env,ux,env.holds reg cf entry,tj,high,upper,
    env.node reg cf entry mx cx cmp.root,env.node reg cf entry mx cx cmp.current⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
