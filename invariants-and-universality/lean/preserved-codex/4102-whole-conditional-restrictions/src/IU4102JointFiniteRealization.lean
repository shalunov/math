import IU4102JointLocalExchange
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

theorem finiteRealization (H : ZF V) (hw : omega w) (P : V → V → Prop)
    (φ : F) (ρ : Nat → V)
    (read : ∀ b π m n, sat φ (push n (push m (push π (push b (push w ρ))))) ↔ P m n)
    (target : ∀ m n, P m n → n ∈ w)
    (forward : ∀ m n n', P m n → P m n' → n = n')
    (reverse : ∀ m m' n, P m n → P m' n → m = m' ) (dw : d ∈ w) :
    ∃ π, LocalPermutation w π ∧ ∀ m n, m ∈ d → P m n → val π m n := by
  refine stepInduction H hw
    (fun b => ∃ π, LocalPermutation w π ∧ ∀ m n, m ∈ b → P m n → val π m n)
    (ex (both (localPermutationF 2 0)
      (.all (.all (.imp (.mem 1 3) (.imp φ (valF 2 1 0))))))) (push w ρ)
    (by intro; simp only [exS,andS,localPermutationS,sat,read,valS,push]) ?_ ?_ d dw
  · intro b bw empty
    obtain ⟨π,per,id'⟩ := exchange H bw bw
    refine ⟨π,⟨per,b,bw,?_⟩,fun m _ mb _ => (empty m mb).elim⟩
    intro m n mn _
    rcases ((id' _ _).mp mn).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,e'⟩
    · rfl
    · rfl
    exact e'.symm
  rintro b s bw _ bs ⟨π,gπ,prev⟩
  by_cases hit : ∃ n, P b n
  · obtain ⟨t,bt⟩ := hit
    obtain ⟨f,gf,pick,keep⟩ := gπ.exchangeInto H hw bw (target _ _ bt)
    refine ⟨f,gf,?_⟩
    intro m n ms mn
    rcases (bs m).mp ms with mb|rfl
    · have ne : m ≠ b := fun e => irref H _ (e ▸ mb)
      refine keep _ _ (prev _ _ mb mn) ne ?_
      intro e
      subst n
      exact ne (reverse _ _ _ mn bt)
    exact (forward _ _ _ bt mn) ▸ pick
  refine ⟨π,gπ,?_⟩
  intro m n ms mn
  rcases (bs m).mp ms with mb|rfl
  · exact prev _ _ mb mn
  exact (hit ⟨n,mn⟩).elim


end IU4102.Native
