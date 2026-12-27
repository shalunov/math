import IU4102TailChoices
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



def OuterWindows (w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ r b, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b →
    MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∀ x y x' y' d, IncidentLevel a k i j l x y → IncidentLevel a k i j l x' y' → d ∈ w →
    ∃ b₀ b₁, b₀ ∈ w ∧ b₁ ∈ w ∧
    ∀ t₀ t₁ c h₀ h₁ g₀ g₁, t₀ ∈ w → t₁ ∈ w → t₀ ∉ b₀ → t₁ ∉ b₁ → c ∈ w →
      maps h₀ w w → maps h₁ w w → maps g₀ w w → maps g₁ w w →
      ∃ U₂ U₃ m₀ m₁ Y₂ Y₃ s, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₂ U₃ Y₂ Y₃ s b ∧ maps s w w ∧ SameWord r s b ∧
        Revision w a L W k S₀ U₀ U₂ ∧ Revision w a L W k S₁ U₁ U₃ ∧
        rel U₂ x m₀ t₀ ∧ rel U₃ x' m₁ t₁ ∧ FreshAt p₂ e₂ k i x m₀ c ∧ FreshAt p₃ e₃ k i x' m₁ c ∧
        Fits a k x y t₀ d h₀ g₀ Y₂ ∧ Fits a k x' y' t₁ d h₁ g₁ Y₃

theorem outerWindows (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (below : RawBelow D₀ D₁ k) (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁) :
    OuterWindows w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ r b old marks₀ marks₁ x y x' y' d ax ay dw
  obtain ⟨b₀,bw₀,use₀⟩ := left.tails H trees ki ij jl ia old.move₀.per marks₀ x y d ax dw
  obtain ⟨b₁,bw₁,use₁⟩ := right'.tails H trees ki ij jl ia old.move₁.per marks₁ x' y' d ay dw
  refine ⟨b₀,b₁,bw₀,bw₁,?_⟩
  intro t₀ t₁ c h₀ h₁ g₀ g₁ tw₀ tw₁ tb₀ tb₁ cw gh₀ gh₁ gg₀ gg₁
  obtain ⟨U₂,m₀,rev₀,mt₀,fresh₀,read₀⟩ := use₀ t₀ c h₀ g₀ tw₀ tb₀ cw gh₀ gg₀
  obtain ⟨U₃,m₁,rev₁,mt₁,fresh₁,read₁⟩ := use₁ t₁ c h₁ g₁ tw₁ tb₁ cw gh₁ gg₁
  obtain ⟨Y₂,Y₃,s,new',gs,rs⟩ := old.revise H trees num bank chart mask pair' ka below rev₀ rev₁
  exact ⟨U₂,U₃,m₀,m₁,Y₂,Y₃,s,new',gs,rs,rev₀,rev₁,mt₀,mt₁,fresh₀,fresh₁,
    read₀ _ new'.move₀,read₁ _ new'.move₁⟩

end IU4102.Native
