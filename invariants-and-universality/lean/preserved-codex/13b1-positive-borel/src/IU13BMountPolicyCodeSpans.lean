import IU13BMountPolicyCodeRaisedRead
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

def Spans (e : Equipped a₀ Tree Subtype High Cap) (νH k d x τ w g : M.obj) :=
  ∀ z, M.mem z δ → ∃ ρ i α E l p P T c j a y C B J f,
    M.mem z ρ ∧ M.mem τ ρ ∧ Inaccessible M ρ ∧
    M.mem w (M.app W ρ) ∧ M.mem (M.app e.payload w) (M.app W ρ) ∧
    M.mem ρ i ∧ Inaccessible M i ∧ Extracted a₀ νH g (M.succ k) d i α E l p ∧
    Transport a₀ νH g (M.succ k) d i α E P T c j a (M.app e.lang x) y C B (M.app e.payload x) J ∧
    Raised a₀ α ρ d T j f ∧
    ReadsUntil a₀ νH (M.succ k) ρ a (M.app e.lang x) y (M.app e.payload x) J f ∧
    RealizedBelow e k w νH a

theorem ReadyReply.spans (reply : ReadyReply e νH k X s t u d x τ w g h)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH) (kw : M.mem k M.omega) :
    Spans e νH k d x τ w g := by
  intro z zd
  obtain ⟨ρ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,zr,tr,reg,wr,pr,it₀,_⟩ := reply.2.2.2 _ zd
  obtain ⟨i,α,E,l,p,P,T,c,j,a,C₀,y,C,B,J,ri,_,mi,_,_,it,_,eq,trans,below⟩ :=
    reply.2.2.2 _ it₀.id
  subst C₀
  have dr := reg.1.1.1 _ tr _ reply.1.jump
  obtain ⟨f,raised⟩ := trans.raise cf dt dr ri it.above it.inside reg it.inaccessible
  exact ⟨ρ,i,α,E,l,p,P,T,c,j,a,y,C,B,J,f,zr,tr,reg,wr,pr,ri,mi,it,trans,raised,
    raised.read trans bt db (M.laws.infinity.1.2 _ kw) dr ri it.above it.inside reg,below⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
