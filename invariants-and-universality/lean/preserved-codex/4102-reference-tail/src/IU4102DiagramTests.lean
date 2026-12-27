import IU4102CodeFibres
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


def columnZeroF (i r n : Nat) : F :=
  alt (both (alt (voidF i) (limF i)) (vacantDigitF r n))
    (both (ex (succF 0 (i+1))) (.mem n r))

theorem columnZeroS (s : Nat → V) (i r n : Nat) :
    sat (columnZeroF i r n) s ↔ ColumnZero (s i) (s r) (s n) := by
  simp only [columnZeroF,ColumnZero,orS,andS,voidS,limS,vacantDigitS,VacantDigit,exS,succS,sat,push]

def nearF (w I z o N k D T : Nat) : F :=
  .all (.all (.all (.all (.all (.all (.imp (.mem 5 (k+6))
    (.imp (cellPositionF (w+6) (I+6) (z+6) (o+6) (N+6) 5 4 3 2)
      (.imp (relF (D+6) 4 3 1) (.imp (relF (T+6) 4 3 0)
        (both (iffF (columnZeroF 4 1 2) (columnZeroF 4 0 2))
          (.imp (limF 4) (.all (iffF (valF 2 3 0) (valF 1 3 0))))))))))))))

theorem nearS (s : Nat → V) (w I z o N k D T : Nat) :
    sat (nearF w I z o N k D T) s ↔ Near (s w) (s I) (s z) (s o) (s N) (s k) (s D) (s T) := by
  simp only [nearF,Near,sat,cellPositionS,relS,andS,iffS,columnZeroS,limS,valS,push]

theorem Near.symm (ne : Near w I z o N k D T) : Near w I z o N k T D := by
  intro j i m n r s jk pos mr ms
  have eq := ne j i m n s r jk pos ms mr
  exact ⟨eq.1.symm,fun l d => (eq.2 l d).symm⟩

def DiagramOpen (w I z o N X U : V) : Prop :=
  ∀ D, D ∈ U → ∃ k, k ∈ w ∧ ∀ T, T ∈ X → Near w I z o N k D T → T ∈ U

def diagramOpenF (w I z o N X U : Nat) : F :=
  .all (.imp (.mem 0 (U+1)) (ex (both (.mem 0 (w+2)) (.all (.imp (.mem 0 (X+3))
    (.imp (nearF (w+3) (I+3) (z+3) (o+3) (N+3) 1 2 0) (.mem 0 (U+3))))))))

theorem diagramOpenS (s : Nat → V) (w I z o N X U : Nat) :
    sat (diagramOpenF w I z o N X U) s ↔
      DiagramOpen (s w) (s I) (s z) (s o) (s N) (s X) (s U) := by
  simp only [diagramOpenF,DiagramOpen,sat,exS,andS,nearS,push]

def DiagramDense (w I z o N X U : V) : Prop :=
  ∀ D k, D ∈ X → k ∈ w → ∃ T, T ∈ X ∧ Near w I z o N k D T ∧ T ∈ U

def diagramDenseF (w I z o N X U : Nat) : F :=
  .all (.all (.imp (.mem 1 (X+2)) (.imp (.mem 0 (w+2)) (ex (both (.mem 0 (X+3))
    (both (nearF (w+3) (I+3) (z+3) (o+3) (N+3) 1 2 0) (.mem 0 (U+3))))))))

theorem diagramDenseS (s : Nat → V) (w I z o N X U : Nat) :
    sat (diagramDenseF w I z o N X U) s ↔
      DiagramDense (s w) (s I) (s z) (s o) (s N) (s X) (s U) := by
  simp only [diagramDenseF,DiagramDense,sat,exS,andS,nearS,push]

def DiagramTests (w I z o N X T : V) : Prop :=
  graph T (el w) (fun U => sub U X ∧ DiagramOpen w I z o N X U ∧ DiagramDense w I z o N X U)

def diagramTestsF (w I z o N X T : Nat) : F :=
  both (.all (.imp (.mem 0 (T+1)) (ex (ex (both (.mem 1 (w+3)) (both
    (both (subF 0 (X+3)) (both (diagramOpenF (w+3) (I+3) (z+3) (o+3) (N+3) (X+3) 0)
    (diagramDenseF (w+3) (I+3) (z+3) (o+3) (N+3) (X+3) 0))) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (T+1) 0)))

theorem diagramTestsS (s : Nat → V) (w I z o N X T : Nat) :
    sat (diagramTestsF w I z o N X T) s ↔
      DiagramTests (s w) (s I) (s z) (s o) (s N) (s X) (s T) := by
  simp only [diagramTestsF,DiagramTests,graph,el,sat,exS,andS,subS,diagramOpenS,diagramDenseS,pairS,totalS,push]


end IU4102.Native
