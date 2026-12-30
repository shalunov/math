import B2BothPayoffs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

def edgeRecord (V : ZFCModel.{0}) (A T f κ ℓ I K E₁ E₂ : V.obj) :=
  V.ordered ℓ (V.ordered κ (V.ordered A (V.ordered T (V.ordered f
    (V.ordered I (V.ordered K (V.ordered E₁ E₂)))))))

def issuedEdge.record (a : issuedEdge V A T f) :=
  edgeRecord V A T f a.κ a.ℓ a.I a.K a.E₁ a.E₂

structure localMove (V : ZFCModel.{0}) (δ W H κ ℓ θ R Y j A : V.obj) where
  T : V.obj
  f : V.obj
  I : V.obj
  K : V.obj
  Z : V.obj
  V₀ : V.obj
  E₁ : V.obj
  E₂ : V.obj
  G : V.obj
  W₀ : V.obj
  q : V.obj
  issuer : NominalIssuer V δ W H κ ℓ θ A R Y j
  before : V.isTrans A
  after : V.isTrans T
  step : Elementary V A T f
  edge : NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f
  small : V.mem T (V.app W δ)
  table : V.mem (edgeRecord V A T f κ ℓ I K E₁ E₂) (V.app W δ)

def localMove.issue (a : localMove V δ W H κ ℓ θ R Y j A) : issuedEdge V A a.T a.f :=
  ⟨δ,W,H,κ,ℓ,θ,R,Y,j,a.I,a.K,a.Z,a.V₀,a.E₁,a.E₂,a.G,a.W₀,a.q,a.issuer,a.edge⟩

theorem choose_local_move (w : NominalIssuer V δ W H κ ℓ θ A R Y j) (tr : V.isTrans A) :
    Nonempty (localMove V δ W H κ ℓ θ R Y j A) := by
  obtain ⟨b,ba⟩ := w.a0
  obtain ⟨I,O,N,D,P,F,L,J,Q,S,T,C,B,f,o⟩ :=
    actual_selected_chosen_issuer w.h w.v w.kδ w.ωκ w.kell w.ellδ w.θo w.δθ
      w.r w.ty w.el w.fixed w.jump w.inside w.agree w.ax tr ba
  have kx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ
  have lx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.ellδ
  obtain ⟨K,Z,V₀,E₁,E₂,G,W₀,q,c⟩ :=
    actual_selected_short_carrier w.h w.v w.θo w.δθ kx lx w.ax ba o
  have d := actual_aligned_nominal w.h w.v w.θo w.δθ w.ax o c
  have fx := rank_map_mem w.h w.v w.ax o.small o.arrow.1
  have pack {x y} (a : V.mem x (V.app W δ)) (b : V.mem y (V.app W δ)) :=
    rank_limit_closed_ordered w.v w.h.1.1 (inaccessible_no_last_rank w.h) a b
  exact ⟨T,f,I,K,Z,V₀,E₁,E₂,G,W₀,q,w,tr,o.target,o.arrow,d,o.small,
    pack lx (pack kx (pack w.ax (pack o.small (pack fx
      (pack c.labels (pack c.domain (pack c.unary c.binary)))))))⟩


end IU13B2.Dyadic.InternalTree.Loom
