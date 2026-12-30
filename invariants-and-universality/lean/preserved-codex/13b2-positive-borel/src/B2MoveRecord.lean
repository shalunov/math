import B2MoveEdge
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

def recordAt (V : ZFCModel.{0}) (A T f κ ℓ I K E₁ E₂ x : V.obj) :=
  ∃ a b c d e g h, a = V.ordered E₁ E₂ ∧ b = V.ordered K a ∧ c = V.ordered I b ∧
    d = V.ordered f c ∧ e = V.ordered T d ∧ g = V.ordered A e ∧ h = V.ordered κ g ∧
    x = V.ordered ℓ h

theorem recordAt.definable (V : ZFCModel.{0}) (a t f k l i u e d x : Nat) :
    V.D (fun s => recordAt V (s a) (s t) (s f) (s k) (s l) (s i) (s u) (s e) (s d) (s x)) := by
  unfold recordAt
  sets16410

theorem recordAt.eq : recordAt V A T f κ ℓ I K E₁ E₂ x ↔
    x = edgeRecord V A T f κ ℓ I K E₁ E₂ := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl
  exact fun h => ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

def moveRow (V : ZFCModel.{0}) (o κ ℓ A j x : V.obj) :=
  ∃ I K Z V₀ E₁ E₂ G W₀ q T f, internalElementary V o A T f ∧ V.isTrans T ∧
    readEdge V o κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f ∧ recordAt V A T f κ ℓ I K E₁ E₂ x

theorem moveRow.definable (V : ZFCModel.{0}) (o k l a j x : Nat) :
    V.D (fun s => moveRow V (s o) (s k) (s l) (s a) (s j) (s x)) := by
  unfold moveRow Sets.isTrans
  repeat first | apply readEdge.definable | apply recordAt.definable | apply move_elementary |
    apply ZFCModel.D.both | apply ZFCModel.D.atom | apply ZFCModel.D.some |
    apply ZFCModel.D.every | apply ZFCModel.D.imp

def moveCode (V : ZFCModel.{0}) (o δ H κ θ A x : V.obj) :=
  ∃ ℓ R Y j, V.mem κ ℓ ∧ V.mem ℓ δ ∧ issuerCode V o κ ℓ θ H R Y j ∧
    moveRow V o κ ℓ A j x

theorem moveCode.definable (V : ZFCModel.{0}) (o d h k t a x : Nat) :
    V.D (fun s => moveCode V (s o) (s d) (s h) (s k) (s t) (s a) (s x)) := by
  unfold moveCode
  repeat first | apply moveRow.definable | apply issuerCode.definable |
    apply ZFCModel.D.both | apply ZFCModel.D.atom | apply ZFCModel.D.some


end IU13B2.Dyadic.InternalTree.Loom
