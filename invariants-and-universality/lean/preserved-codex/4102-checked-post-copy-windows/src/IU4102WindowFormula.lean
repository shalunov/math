import IU4102RecordCell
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



def recordedCellF (w L W S U D i t n : Nat) : F :=
  ex (both (rowF (S+1) (i+1) 0) (both (relF (U+1) (i+1) 0 (t+1))
    (both (.all (.imp (succF 0 (i+2)) (ex (both (rowF (S+3) 1 0) (relF (U+3) 1 0 (n+3))))))
      (.imp (limF (i+1)) (.all (.imp (relF (D+2) (i+2) 1 0) (.all (.all
        (.imp (treeLocationF (w+4) (L+4) (W+4) (i+4) 2 (n+4) 1 0) (rowF (S+4) 1 0))))))))))

theorem recordedCellS (e : Nat → V) (w L W S U D i t n : Nat) :
    sat (recordedCellF w L W S U D i t n) e ↔
    RecordedCell (e w) (e L) (e W) (e S) (e U) (e D) (e i) (e t) (e n) := by
  simp only [recordedCellF,RecordedCell,MarkedTarget,MarkedPathDigit,sat,exS,andS,rowS,
    relS,succS,limS,treeLocationS,push]

def recordedWindowF (w L W I z o N S U D b : Nat) : F :=
  .all (.all (.all (.all (.imp (.mem 3 (b+4))
    (.imp (cellPositionF (w+4) (I+4) (z+4) (o+4) (N+4) 3 2 1 0)
      (recordedCellF (w+4) (L+4) (W+4) (S+4) (U+4) (D+4) 2 1 0))))))

theorem recordedWindowS (e : Nat → V) (w L W I z o N S U D b : Nat) :
    sat (recordedWindowF w L W I z o N S U D b) e ↔
    RecordedWindow (e w) (e L) (e W) (e I) (e z) (e o) (e N) (e S) (e U) (e D) (e b) := by
  simp only [recordedWindowF,RecordedWindow,sat,cellPositionS,recordedCellS,push]

end IU4102.Native
