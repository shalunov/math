import IU13BMountPolicyCodeMarkRank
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

theorem Envelope.node (cf : M.Cofinality θ θ)
    (entered : Entered e₁ f τ q w)
    (mx : M.mem a₁.marks (M.app V μ)) (cx : M.mem (M.power a₁.codes) (M.app V μ))
    (node : e₁.atoms.node w s t) :
    ActualPayloadNode M (M.app f' e₁.payload) (M.app f' a₁.marks) w s t := by
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨_,_,sz,_,_,pz,_⟩ := reg.tables e₁ cf
  have map := RankSets.elementary_literal_map_image env.arrow tr env.trans
    (env.includes _ sz) cx (env.includes _ pz) e₁.pm
  obtain ⟨_,_,_,edge⟩ := env.holds reg cf entered
  obtain ⟨p,key,hit⟩ := (e₁.auth w s t).mp node
  have h := env.arrow.atPair tr env.trans mx key
  obtain ⟨low,small⟩ := reg.mark_rank (a₁ := a₁) key
  rw [env.fixed reg low,env.fixed reg small] at h
  exact ⟨p,h,by rwa [map_at map edge]⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
