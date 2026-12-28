import IU4102JointAllActions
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

theorem OpenTypedChart.moveTests (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (prod : StreamProduct w u v)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (tests : RealTests w T) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      FullSection w I z o k h f V₀ V₁ T x ∧
      ∀ D₀ D₂, LabelRead w I z o k h D₀ x → LabelRead w I z o k f D₂ x →
        ActionSections w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂ := by
  obtain ⟨S,gs,sec'⟩ := full.fullSections H hw num bank ad chart ka zk prod ki ij mid
    gh gf fi fg tests
  obtain ⟨R,gr,move⟩ := orbitTests H hw num ad gs
  obtain ⟨A,ga,both'⟩ := intersectTests H hw gs gr
  refine ⟨A,ga,?_⟩
  intro x gx xa
  obtain ⟨xs,xr⟩ := (both' _).mp xa
  have stable : MovingSections w I z o k h f V₀ V₁ T x := by
    intro π finite
    obtain ⟨y,r,dig,read,pass⟩ := move x gx xr π finite
    exact ⟨y,r,dig,read,sec' y read.1 pass⟩
  exact ⟨sec' x gx xs,fun _ _ wing centre => stable.allActions H hw num bank chart full ka
    zk ki ij mid gh gf fi fg wing centre⟩


end IU4102.Native
