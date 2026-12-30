import B2OldLabels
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

def oldLevels (ι : Inclusion V N₀) (T : V.obj) (T₀ : N₀.obj) :=
  ∀ n, V.mem n V.omega → N₀.app T₀ (ι.j n) = ι.j (V.app T n)

theorem levelTree.image (s : oldLevels ι T T₀) (h : levelTree V γ T) :
    levelTree N₀ (ι.j γ) T₀ := by
  constructor
  · intro n nw w t
    obtain ⟨a,x,rfl⟩ := actual_inclusion_nat ι nw
    rw [s a x] at t
    obtain ⟨v,b,rfl⟩ := (ι.members _ _).mp t
    exact lift_map ι (h.1 a x v b)
  rintro n w ⟨nw,t,_⟩ i j
  obtain ⟨a,x,rfl⟩ := actual_inclusion_nat ι nw
  rw [s a x] at t
  obtain ⟨v,b,rfl⟩ := (ι.members _ _).mp t
  obtain ⟨k,u,rfl⟩ := (ι.members _ _).mp j
  obtain ⟨y,g,l⟩ := h.2 a v ⟨x,b,h.1 a x v b⟩ k u
  have z : V.mem k V.omega := V.omega_ord.1 _ x _ u
  rw [s _ z]
  exact ⟨_,(ι.mem _ _).mpr g,old_subset ι l⟩


end IU13B2.Dyadic.InternalTree.Loom
