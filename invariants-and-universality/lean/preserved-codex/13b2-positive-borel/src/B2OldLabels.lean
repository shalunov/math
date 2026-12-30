import B2SilverDecision
import RelayAlignedBranchNative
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

theorem old_subset (ι : Inclusion V N₀) (h : V.sub a b) : N₀.sub (ι.j a) (ι.j b) := by
  intro u i
  obtain ⟨x,q,rfl⟩ := (ι.members _ _).mp i
  exact (ι.mem _ _).mpr (h _ q)

theorem nodeEdges.image (ι : Inclusion V N₀) (h : nodeEdges V Z R) :
    nodeEdges N₀ (ι.j Z) (ι.j R) := by
  intro u
  constructor
  · intro i
    obtain ⟨z,j,rfl⟩ := (ι.members _ _).mp i
    obtain ⟨a,b,v,w,rfl,q⟩ := (h z).mp j
    exact ⟨_,_,(ι.mem _ _).mpr v,(ι.mem _ _).mpr w,ι.pair a b,old_subset ι q⟩
  rintro ⟨x,y,v,w,rfl,q⟩
  obtain ⟨a,j,rfl⟩ := (ι.members _ _).mp v
  obtain ⟨b,k,rfl⟩ := (ι.members _ _).mp w
  rw [←ι.pair]
  exact (ι.mem _ _).mpr ((h _).mpr ⟨a,b,j,k,rfl,fun t p =>
    (ι.mem _ _).mp (q _ ((ι.mem _ _).mpr p))⟩)

theorem atStage.image (ι : Inclusion V N₀) (lm : V.Map L V.omega U)
    (zero : V.mem V.empty V.omega) (iw : V.mem i V.omega)
    (h : atStage V I J L π i u y) :
    atStage N₀ (ι.j I) (ι.j J) (ι.j L) (ι.j π) (ι.j i) (ι.j u) (ι.j y) := by
  obtain ⟨v,x,w,m,k,t⟩ := h
  unfold atStage
  rw [←ι.zero,lift_app ι lm iw,lift_app ι lm zero]
  refine ⟨(ι.mem _ _).mpr v,_,(ι.mem _ _).mpr w,(ι.graph _ _ _).mpr m,
    fun s => congrArg ι.j (k (ι.inj _ _ s)),?_⟩
  intro a
  obtain ⟨f,j,c⟩ := t ((ι.graph _ _ _).mp a)
  rw [←ι.ordered]
  exact ⟨_,(ι.graph _ _ _).mpr j,(ι.graph _ _ _).mpr c⟩


end IU13B2.Dyadic.InternalTree.Loom
