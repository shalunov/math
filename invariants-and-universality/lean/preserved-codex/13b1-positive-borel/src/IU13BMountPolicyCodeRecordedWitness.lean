import IU13BMountPolicyCodePermuted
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

theorem RealizedBelow.record (below : RealizedBelow e k w β a)
    (bt : M.mem β (M.succ θ)) (kw : M.mem k M.omega)
    (ad : M.mem α δ) (ina : Inaccessible M α) (ta : M.mem τ α)
    (wt : M.mem w e.atoms.types) (wd : M.atPair e.atoms.domain w τ)
    (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (token : w = Rule5.token M τ (M.succ k) (M.app e.payload w)) :
    ∃ t A s f, Permuted a₀ k w β a t α τ (M.app e.payload w) A s f := by
  obtain ⟨t,A,s,g,tb,dt,am,gm,perm,front,order,truth⟩ := below
  have ht := below_le a₀.ord bt tb
  have hu := rank_succ_le a₀.ord ht
  have lang : LanguageRow a₀ (M.succ (M.succ k)) τ (M.app e.lang w) := e.langs w _ _ wt wd wa
  have td := a₀.inc.1.1.1 _ ad _ ta
  have qw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  have ze := a₀.lev.ordinals a₀.ord (below_top ht) M.empty
    ((ord_mem a₀.ord ht).1 _ dt _ (a₀.inc.1.1.1 _ a₀.inc.2.1 _ M.laws.infinity.1.1))
  obtain ⟨f,pad,same⟩ := native_actual_padded_dcp_prefix (M.omega_ord.1 _ qw) gm ze
  have tf := (lang.invariant hu dt td gm pad.1 same).mp truth
  exact ⟨t,A,s,f,tb,dt,ad,ina,ta,token,am,perm,front,
    fun _ hi => (same _ hi).trans (order _ hi),lang.certify hu dt ad ina ta qw pad tf⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
