import B2StripRanks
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

theorem fullSystem.blank (h : fullSystem V π F d J K) (l : stripLetters V κ γ A D)
    (r : rankTree V π γ κ K J A D T)
    (z : ∀ {S' : Set V.obj} (g' : Generic O S'), p ∈ S' →
      let E := extension M g'
      let j := check M g'
      real E (g'.name a) ∧ real E (g'.name b) ∧
        ¬sectionSearch E (j π) (j K) (j d) (g'.name a) (g'.name b)) :
    blankSection M γ T a b p := by
  intro S' g' u
  obtain ⟨x',y',q⟩ := z g' u
  let ι := checkInclusion M g'
  exact ⟨(r.image ι).levels _ _,fun v => (h.images ι).reject q
    ((r.receiving ι h.base.1 l.bank x' y').mp v)⟩

theorem comparisonPacket.reweighted (c : comparisonPacket M R γ T U d e K L B β X Z 𝒥)
    (g₀ : forcesGap M γ T U a b p) (l : stripLetters V κ ξ A D)
    (h₁ : fullSystem V d F e J K) (h₂ : fullSystem V d H e I L)
    (r₁ : rankTree V d ξ κ K J A D P) (r₂ : rankTree V d ξ κ L I A D Q) :
    blankSection M ξ P a b p ∧ blankSection M ξ Q a b p := by
  constructor
  · apply h₁.blank l r₁
    intro S' g' u
    have t := (forcesGap.truth c.trees.1 M g').mpr ⟨_,u,g₀⟩
    exact ⟨t.1,t.2.1,mt (((c.trees.2.2.2.2 g').1 _ _ t.1 t.2.1).mpr) t.2.2.2.1⟩
  apply h₂.blank l r₂
  intro S' g' u
  have t := (forcesGap.truth c.trees.1 M g').mpr ⟨_,u,g₀⟩
  exact ⟨t.1,t.2.1,mt (((c.trees.2.2.2.2 g').2 _ _ t.1 t.2.1).mpr) t.2.2.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
