import IU4102MatchEncode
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


def BaseFit (k b S U D Z : V) : Prop :=
  ∀ m x p q n, row S k m → rel U k m x → x ∈ b → rel D k m p → rel Z k x q → n ∈ b →
    (ColumnZero k p n ↔ ColumnZero k q n)

def LinkFit (k i b S U D Z : V) : Prop :=
  ∀ m n x y, row S i m → row S k n → rel U i m x → rel U k n y → x ∈ b → y ∈ b →
    (LinkBit D i m n ↔ LinkBit Z i x y)

def baseFitF (k b S U D Z : Nat) : F :=
  (.all (.all (.all (.all (.all (.imp (rowF (S+5) (k+5) 4)
    (.imp (relF (U+5) (k+5) 4 3)
    (.imp (.mem 3 (b+5))
    (.imp (relF (D+5) (k+5) 4 2)
    (.imp (relF (Z+5) (k+5) 3 1)
    (.imp (.mem 0 (b+5))
    (iffF (columnZeroF (k+5) 2 0) (columnZeroF (k+5) 1 0)))))))))))))

theorem baseFitS (ρ : Nat → V) (k b S U D Z : Nat) :
    sat (baseFitF k b S U D Z) ρ ↔ BaseFit (ρ k) (ρ b) (ρ S) (ρ U) (ρ D) (ρ Z) := by
  simp only [baseFitF,BaseFit,sat,rowS,relS,iffS,columnZeroS,push]


def linkFitF (k i b S U D Z : Nat) : F :=
  (.all (.all (.all (.all (.imp (rowF (S+4) (i+4) 3)
    (.imp (rowF (S+4) (k+4) 2)
    (.imp (relF (U+4) (i+4) 3 1)
    (.imp (relF (U+4) (k+4) 2 0)
    (.imp (.mem 1 (b+4))
    (.imp (.mem 0 (b+4))
    (iffF (linkBitF (D+4) (i+4) 3 2) (linkBitF (Z+4) (i+4) 1 0))))))))))))

theorem linkFitS (ρ : Nat → V) (k i b S U D Z : Nat) :
    sat (linkFitF k i b S U D Z) ρ ↔ LinkFit (ρ k) (ρ i) (ρ b) (ρ S) (ρ U) (ρ D) (ρ Z) := by
  simp only [linkFitF,LinkFit,sat,rowS,relS,iffS,linkBitS,push]


def keptOnF (S U T : Nat) : F :=
  (.all (.all (.all (.imp (rowF (S+3) 2 1)
    (.imp (relF (U+3) 2 1 0)
    (relF (T+3) 2 1 0))))))

theorem keptOnS (ρ : Nat → V) (S U T : Nat) :
    sat (keptOnF S U T) ρ ↔ KeepsAssignments (ρ S) (ρ U) (ρ T) := by
  simp only [keptOnF,KeepsAssignments,sat,rowS,relS,push]


def growsF (w a L W S U T R : Nat) : F :=
  both (markBankF w a L W T) (both (actBankF w a R)
    (both (bankParentLawF w a L W R) (both (includesMarksF S T) (keptOnF S U R))))

theorem growsS (ρ : Nat → V) (w a L W S U T R : Nat) :
    sat (growsF w a L W S U T R) ρ ↔
      Grows (ρ w) (ρ a) (ρ L) (ρ W) (ρ S) (ρ U) (ρ T) (ρ R) := by
  simp only [growsF,andS,markBankS,actBankS,bankParentLawS,includesMarksS,keptOnS]
  exact ⟨fun ⟨b,h,p,z⟩ => ⟨b,⟨⟨h⟩,p⟩,z⟩,fun ⟨b,per,z⟩ => ⟨b,per.family,per.parent,z⟩⟩

def reachesBoundF (S U i d : Nat) : F :=
  .all (.imp (.mem 0 (d+1)) (ex (both (rowF (S+2) (i+2) 0) (relF (U+2) (i+2) 0 1))))

theorem reachesBoundS (ρ : Nat → V) (S U i d : Nat) :
    sat (reachesBoundF S U i d) ρ ↔ MarksThrough (ρ S) (ρ U) (ρ i) (ρ d) := by
  simp only [reachesBoundF,sat,MarksThrough,MarkedTarget,exS,andS,rowS,relS,push]


end IU4102.Native
