import IU4102AnyThree
import IU4102WindowBank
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

variable {c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}
variable {priv₀' priv₁' local₀' local₁' : Prop}

theorem CrossBanks.pullHit (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (left' : PairSide w a L W k i j c₀' p₀' q₀' e₀' priv₀' local₀')
    (right' : PairSide w a L W k i j c₁' p₁' q₁' e₁' priv₁' local₁')
    (one : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (two : OpenTypedChart w a I z o N X k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' V₂ V₃)
    (cross : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (tw : tower w a L C E Q) (ad : AD w)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (hit : ResidualHit w t f V₂ V₃) : ResidualHit w t f V₀ V₁ := by
  obtain ⟨D,tests,go⟩ := hit
  obtain ⟨G',gg,run⟩ := cross.transportTests H trees num bank chart prod ka ki ij
    left right left' right' one two ad tests
  refine ⟨G',gg,?_⟩
  intro x gx px
  obtain ⟨y,gy,py,mv⟩ := run x gx px
  obtain ⟨A',xa⟩ := total one.graphs.1 gx
  obtain ⟨B',xb⟩ := total one.graphs.2 gx
  obtain ⟨C',D',yc,yd,hit'⟩ := go y gy py
  exact ⟨A',B',xa,xb,(data.observedReindexed H trees.nats trees.height trees.ladders tw gt rt
    ⟨U₀,mv.1 _ _ xa yc⟩ ⟨U₁,mv.2 _ _ xb yd⟩).mpr hit'⟩

#print axioms CrossBanks.pullHit
end IU4102.Native
