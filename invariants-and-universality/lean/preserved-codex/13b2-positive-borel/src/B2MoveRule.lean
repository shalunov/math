import B2PositionStart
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

variable {V₀ E₁ E₂ o c' : V.obj}

theorem move_elementary (V : ZFCModel.{0}) (o x y j : Nat) :
    V.D (fun s => internalElementary V (s o) (s x) (s y) (s j)) := by
  obtain ⟨f,v⟩ := elementary_form o x y j
  exact ⟨f,v V⟩

theorem move_levels (V : ZFCModel.{0}) (x y : Nat) :
    V.D (fun s => CodeLevels V (s x) (s y)) := by
  obtain ⟨f,v⟩ := levels_form x y
  exact ⟨f,v V⟩

def issuerCode (V : ZFCModel.{0}) (o κ ℓ θ H R Y j : V.obj) :=
  ∃ a b c X D Z U, a = V.succ ℓ ∧ b = V.succ a ∧ c = V.succ b ∧
    CodeLevels V θ R ∧ V.atPair R θ X ∧ V.atPair R c D ∧ V.isTrans Y ∧
    internalElementary V o X Y j ∧ V.atPair j H Z ∧ V.atPair j κ U ∧
    (∀ x, V.mem x κ → V.atPair j x x) ∧ V.mem c U ∧ V.sub D Y ∧
    ∀ x, V.mem x D → (V.mem x H ↔ V.mem x Z)

theorem issuerCode.definable (V : ZFCModel.{0}) (o k l t h r y j : Nat) :
    V.D (fun s => issuerCode V (s o) (s k) (s l) (s t) (s h) (s r) (s y) (s j)) := by
  unfold issuerCode Sets.isTrans
  repeat first | apply move_elementary | apply move_levels | apply ZFCModel.D.atom |
    apply ZFCModel.D.atPair | apply ZFCModel.D.succEq | apply ZFCModel.D.sub |
    apply ZFCModel.D.both | apply ZFCModel.D.iff | apply ZFCModel.D.imp |
    apply ZFCModel.D.some | apply ZFCModel.D.every


end IU13B2.Dyadic.InternalTree.Loom
