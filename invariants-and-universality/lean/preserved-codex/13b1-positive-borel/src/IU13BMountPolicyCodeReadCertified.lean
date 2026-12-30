import IU13BMountPolicyCodeCertified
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

theorem FixedRow.read (cert : FixedRow a₀ β α d q f B)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (ad : M.mem α δ) (ina : Inaccessible M α) (da : M.mem d α)
    (qw : M.mem q M.omega) :
    M.Map f M.omega (M.app Tower β) ∧
    ∃ D, LanguageRow a₀ q d D ∧ typeTruth M D (M.app a₀.sats β) f B := by
  obtain ⟨p,S,C,pl,_,cu,_,valid,pk,row⟩ := cert
  have inc : M.sub (M.app W δ) (M.app Tower β) := by
    rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord (below_top (below_le a₀.ord bt (at_top _ _))) db
  have ze := inc _ (a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _
    (a₀.inc.1.1.1 _ a₀.inc.2.1 _ M.laws.infinity.1.1))
  obtain ⟨a,cut,_⟩ := native_actual_padded_dcp_prefix (M.omega_ord.1 _ qw) pk.1 ze
  obtain ⟨D,_,T,_,_,_,du,_,lang,_,direct,s,_⟩ :=
    a₀.reference bt db ad ina da da qw cut
  have tr := a₀.lev.trans a₀.ord bt
  have rw := tr _ (a₀.lev.mono a₀.ord bt (at_top _ _) _
    (inc _ (parse_raw_rank a₀.inc a₀.stages a₀.sy)))
  have old := read_row (a₀ := a₀) tr rw a₀.rawFree.eqn cu du direct pl valid pk row s
  exact ⟨pk.1,D,lang,old.2⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
