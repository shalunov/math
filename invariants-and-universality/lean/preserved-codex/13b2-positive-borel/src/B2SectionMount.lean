import B2StageMount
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

theorem stagePattern.returns
    (t : stagePattern V I J L π (sectionLevels V T x y) R X W d)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary V (V.app L V.empty) Q π)
    (r : nodeEdges V Z R) (l : levelTree V γ (sectionLevels V T x y))
    (rx : V.mem x (C V)) (ry : V.mem y (C V))
    (m : moveAlphabet N₀ (ι.j A) Y₀') (start : V.mem V.empty B) (sub : V.sub B V.omega)
    (play : NominalOldPlay ι L I J B (ι.j π) (ι.j Q)) :
    ordinalProjection V γ T x y := by
  obtain ⟨E,e⟩ := t.extension_list ι m lm bd
  have u := actual_inclusion_elementary ι root
  obtain ⟨_,_,p,_⟩ := e.mounted orig fw tr lm bd u start sub play
  have h : oldLevels ι (sectionLevels V T x y) (sectionLevels N₀ (ι.j T) (ι.j x) (ι.j y)) :=
    fun _ v => levelImage ι T x y v
  have b := u.1
  rw [←lift_app ι lm V.laws.infinity.1.1,ι.zero] at b
  apply (ordinalProjection.absolute ι rx ry).mp
  exact sectionLevels.passes.mp ((t.image h lm).projection p b (r.image ι) (l.image h))


end IU13B2.Dyadic.InternalTree.Loom
