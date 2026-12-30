import B2AbsoluteHeight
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

def denseHeightAt (V : ZFCModel.{0}) (C₀ E o γ T a b p w α : V.obj) :=
  ∀ q, V.atPair E q p → ∃ r, V.atPair E r q ∧ settlesAt V C₀ E o γ T a b r w α

theorem denseHeightAt.definable (C₀ E o γ T a b p w α : Nat) :
    V.D (fun s => denseHeightAt V (s C₀) (s E) (s o) (s γ) (s T) (s a)
      (s b) (s p) (s w) (s α)) := by
  unfold denseHeightAt
  apply ZFCModel.D.every
  apply ZFCModel.D.imp
  · int16410
  apply ZFCModel.D.some
  apply ZFCModel.D.both
  · int16410
  exact settlesAt.definable (C₀+2) (E+2) (o+2) (γ+2) (T+2) (a+2) (b+2) 0 (w+2) (α+2)

noncomputable def denseHeight (M : Presentation O) (γ T a b p w α : V.obj) :=
  denseHeightAt V M.carrier M.edges (oldLabel M V.omega) (oldLabel M γ) (oldLabel M T) a b p w α

theorem denseHeight.read (d : denseHeight M γ T a b p w α)
    (k : IU11121.Forcing.Refines O q p) :
    ∃ r, IU11121.Forcing.Refines O r q ∧ settles M γ T a b r w α := by
  obtain ⟨r,u,g'⟩ := d _ ((M.edge _ _).mpr k)
  exact ⟨r,(M.edge _ _).mp u,g'⟩

theorem settles.dense (c : settles M γ T a b p w α) : denseHeight M γ T a b p w α := by
  intro q x
  have l := (M.edge _ _).mp x
  exact ⟨q,(M.edge _ _).mpr ⟨l.1,l.1,O.refl q l.1⟩,c.down l⟩


end IU13B2.Dyadic.InternalTree.Loom
