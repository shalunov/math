import IU4102JointObstruction
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

variable {P' : V}

def AlignedWitness (w I z o N k h₀ h₁ u v D r : V) : Prop :=
  ∃ x y b, val u r x ∧ val v r y ∧ maps b w w ∧ Passes w D b ∧
    AlignedDigits w I z o N k h₀ x b ∧ AlignedDigits w I z o N k h₁ y b

def jointWireF (w I z o N k h x b : Nat) : F :=
  .all (.all (.imp (labelWireF (w+2) (I+2) (z+2) (o+2) (N+2) (k+2) (h+2) 1 0)
    (.all (iffF (valF (x+3) 2 0) (valF (b+3) 1 0)))))

theorem jointWireS (ρ : Nat → V) (w I z o N k h x b : Nat) :
    sat (jointWireF w I z o N k h x b) ρ ↔
    AlignedDigits (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ h) (ρ x) (ρ b) := by
  simp only [jointWireF,AlignedDigits,sat,iffS,valS,labelWireS,push]

def alignedWitnessF (w I z o N k h₀ h₁ u v D r : Nat) : F :=
  ex (ex (ex (both (valF (u+3) (r+3) 2) (both (valF (v+3) (r+3) 1)
    (both (mapsF 0 (w+3) (w+3)) (both (internalPassesF (w+3) (D+3) 0)
      (both (jointWireF (w+3) (I+3) (z+3) (o+3) (N+3) (k+3) (h₀+3) 2 0)
        (jointWireF (w+3) (I+3) (z+3) (o+3) (N+3) (k+3) (h₁+3) 1 0))))))))

theorem alignedWitnessS (ρ : Nat → V) (w I z o N k h₀ h₁ u v D r : Nat) :
    sat (alignedWitnessF w I z o N k h₀ h₁ u v D r) ρ ↔
    AlignedWitness (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ h₀) (ρ h₁)
      (ρ u) (ρ v) (ρ D) (ρ r) := by
  simp only [alignedWitnessF,AlignedWitness,exS,andS,valS,mapsS,internalPassesS,jointWireS,push]

end IU4102.Native
