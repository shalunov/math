import IU4102JointSimultaneousBase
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

def Reroute (w I z o π i j : V) : Prop :=
  (∃ m n b, FirstNumber w I z o m n i ∧ val π m b ∧ FirstNumber w I z o b n j) ∨
  ((¬ ∃ m n, FirstNumber w I z o m n i) ∧ i = j)

def rerouteF (w I z o π i j : Nat) : F :=
  alt (ex (ex (ex (both (firstNumberF (w+3) (I+3) (z+3) (o+3) 2 1 (i+3))
    (both (valF (π+3) 2 0) (firstNumberF (w+3) (I+3) (z+3) (o+3) 0 1 (j+3)))))))
    (both (.imp (ex (ex (firstNumberF (w+2) (I+2) (z+2) (o+2) 1 0 (i+2)))) .bot) (.eq i j))

theorem rerouteS (ρ : Nat → V) (w I z o π i j : Nat) :
    sat (rerouteF w I z o π i j) ρ ↔
      Reroute (ρ w) (ρ I) (ρ z) (ρ o) (ρ π) (ρ i) (ρ j) := by
  simp only [rerouteF,Reroute,orS,exS,andS,firstNumberS,sat,valS,Not,push]

theorem FirstNumber.unpair (num : PairNumbering w I z o)
    (first : FirstNumber w I z o m n i) : m ∈ w ∧ n ∈ w := by
  obtain ⟨a,b,aw,bw,ab⟩ := num.decode _ first.1
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ first.2.1 ab
  exact ⟨aw,bw⟩


end IU4102.Native
