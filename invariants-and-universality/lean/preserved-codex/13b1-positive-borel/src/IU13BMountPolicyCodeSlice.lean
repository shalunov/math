import IU13BMountPolicyCodeMountEdge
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

open RankSets
variable {Y₁ Z₁ I₁ K₁ Z₂ V₁ E₁ E₂ G₁ W₁ q₁ T₁ f₁ : M.obj}
variable {D₀ : ZFCModel.{0}}

structure Slice (M : ZFCModel.{0}) (δ W θ d α Signed K R Y j E F H T U P G f c : M.obj) : Prop where
  issuer : ShortIssuer M (M.app R θ) Y j W d α E F H T U P G f c
  fixes : ∀ i, M.mem i d → M.app f i = i
  moves : M.sub α (M.app f d)
  charts : ∀ L, M.mem L (M.app W δ) → M.isTrans L → M.sub d L →
    ∃ V I, IssuerChart M (M.app W δ) d L α E F G V I (M.app f L)
  anchors : ∀ A, M.mem A (M.app W δ) → M.isTrans A → (∃ z, M.mem z A) →
    ∃ f₁, Derived.Edge M δ W θ d α Signed K R Y j A (M.app f A) f₁ ∧
      M.sub f₁ f ∧ (∀ x, M.mem x A → M.app f₁ x = M.app f x) ∧
      ∀ {D₀ : ZFCModel.{0}} (ι : Inclusion M D₀),
        Elementary D₀ (ι.j A) (ι.j (M.app f A)) (ι.j f₁) ∧
        NominalOldStep ι A (M.app f A) f₁ (ι.j (M.app f A)) (ι.j f₁)

theorem TowerRead.stage (h : TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (ina : Inaccessible M d) :
    ∃ T U P G f c, Slice M δ W θ d α Signed K R Y j E F H T U P G f c := by
  obtain ⟨T,U,P,G,f,c,src⟩ := h.quotient cf dt ina
  obtain ⟨_,_,_,_,kit⟩ := h.source.finite.kit
  obtain ⟨fixed,jump⟩ := src.critical a₀.inc a₀.stages h.below h.past (h.within dt)
    h.source.fixed kit.below
  exact ⟨T,U,P,G,f,c,src,fixed,jump,fun _ => h.chart src dt,fun _ => h.mount src dt⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
