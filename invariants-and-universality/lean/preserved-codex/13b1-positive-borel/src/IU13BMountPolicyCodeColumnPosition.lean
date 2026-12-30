import IU13BMountPolicyCodeColumnTruth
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

def ColumnsAt (e₁ : Equipped a₁ Tree Subtype High Cap)
    (r₁ : GStarRound M) (νH d x τ w g : M.obj) :=
  ∀ z, M.mem z δ → ∃ ρ i α E l p P T c j a y C B J f,
    M.mem z ρ ∧ M.mem τ ρ ∧ Inaccessible M ρ ∧
    M.mem w (M.app W ρ) ∧ M.mem (M.app e₁.payload w) (M.app W ρ) ∧
    M.mem ρ i ∧ Inaccessible M i ∧ Extracted a₁ νH g (M.succ r₁.k) d i α E l p ∧
    Transport a₁ νH g (M.succ r₁.k) d i α E P T c j a (M.app e₁.lang x) y C B (M.app e₁.payload x) J ∧
    RealizedBelow e₁ r₁.k w νH a ∧
    ∀ U, ∃ μ V P' f', Staged e₁ (M.ordered a₁.free U) α ρ d T j f μ V P' f' τ w r₁ ∧
      M.mem U (M.app V μ) ∧ DcpAt e₁ f' x r₁.u d r₁.k ∧
      ReadsUntil a₁ νH (M.succ r₁.k) ρ a (M.app e₁.lang x) y (M.app e₁.payload x) J f' ∧
      ∀ b K, PlainRaw a₁ (M.succ r₁.k) b → M.mem K (M.app W d) →
        ∃ R, Column M e₁.atoms.types b (M.app a₁.enc M.empty) K y R ∧
          M.mem R (M.app V μ) ∧
          (M.mem w (M.app f' R) ↔ M.atPair (M.app a₁.sats νH) (fitted a₁ b K w) a)

theorem Position.columns (pos : Position e₁ r₁ νH d x τ w g)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (kw : M.mem r₁.k M.omega) (ut : M.mem r₁.u e₁.atoms.types) :
    ColumnsAt e₁ r₁ νH d x τ w g := by
  intro z zd
  obtain ⟨ρ,i,α,E,l,p,P,T,c,j,a,y,C,B,J,f,zr,tr,mi,wr,pr,ri,ii,it,trans,below,issue⟩ := pos _ zd
  refine ⟨ρ,i,α,E,l,p,P,T,c,j,a,y,C,B,J,f,zr,tr,mi,wr,pr,ri,ii,it,trans,below,?_⟩
  intro U
  obtain ⟨μ,V,P',f',st,read⟩ := issue (M.ordered a₁.free U)
  have vx := st.held.lev.trans st.held.cf.1.1 (at_top _ _)
  exact ⟨μ,V,P',f',st,(ordered_parts vx st.keeps).2,st.dcp cf dt it.inside cmp kw ut,read,
    fun _ _ raw kd => st.column cf dt it.inside raw kd wr trans.lower.oldBound read⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
