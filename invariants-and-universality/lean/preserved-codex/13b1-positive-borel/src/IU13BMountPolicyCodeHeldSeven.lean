import IU13BMountPolicyCodeHeldEntry
import IU13BMountPolicyCodePayloadRule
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

theorem Envelope.rule (cf : M.Cofinality θ θ) (entered : Entered e₁ f τ q w)
    (wr : M.mem (M.app e₁.payload w) (M.app W ρ))
    (qw : M.mem q M.omega) (rm : M.mem R (M.app V μ))
    (plain : Plain M a₁.rawStock a₁.free M.empty q p)
    (law : ∀ u, M.mem u e₁.atoms.types → (M.atPair R u q ↔ M.mem p (M.app e₁.payload u)))
    (hit : M.atPair R w q) (wt : M.mem w e₁.atoms.types) :
    M.atPair (M.app f' R) w q := by
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨_,_,sz,_,_,pz,_⟩ := reg.tables e₁ cf
  obtain ⟨wp,_,_,edge⟩ := env.holds reg cf entered
  have bp := tr _ (env.includes _ pz) _ (e₁.pm.2 _ wt).2
  have bx := (ordered_parts tr bp).2
  have ph := (law _ wt).mp hit
  have px := tr _ bx _ ph
  have qx := env.includes _ (reg.src.trans _ reg.src.nat _ qw)
  have bb : M.mem (M.app e₁.payload w) P' := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sup,_,z⟩ := env.tables
    exact z.covered _ (sup.symm ▸ wr)
  have ans := payload_up env.arrow tr env.trans (env.includes _ sz) (env.includes _ pz)
    rm qx px (fun _ m => (law _ m).mpr) e₁.pm wp bb edge (by rwa [env.plain reg plain])
  rwa [env.natural reg qw] at ans

theorem Envelope.seven (cf : M.Cofinality θ θ) (entered : Entered e₁ f τ q w)
    (seven : RuleSeven e₁) (wr : M.mem (M.app e₁.payload w) (M.app W ρ))
    (qw : M.mem q M.omega) (wt : M.mem w e₁.atoms.types)
    (hx : M.mem e₁.atoms.high (M.app V μ)) (cx : M.mem e₁.atoms.cap (M.app V μ))
    (hh : M.atPair e₁.atoms.high w q) (ch : M.atPair e₁.atoms.cap w q) :
    M.atPair (M.app f' e₁.atoms.high) w q ∧ M.atPair (M.app f' e₁.atoms.cap) w q := by
  obtain ⟨_,_,sched,_,switches⟩ := seven
  obtain ⟨p,b,key,_,_,_,ph,pc,_⟩ := sched _ qw
  exact ⟨env.rule reg cf entered wr qw hx ph (fun _ h => (switches _ _ h qw _ _ key).1) hh wt,
    env.rule reg cf entered wr qw cx pc (fun _ h => (switches _ _ h qw _ _ key).2) ch wt⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
