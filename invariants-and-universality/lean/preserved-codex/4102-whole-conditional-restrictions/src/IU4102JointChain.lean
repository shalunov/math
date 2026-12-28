import IU4102MotionChain
import IU4102MovingBanks
import IU4102FiniteOrbit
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


theorem CrossRespects.chain {Q R T : V → V → Prop}
    (first : CrossRespects i U₀ U₁ Q R) (second : CrossRespects i U₂ U₃ R T)
    (left : ActionComposite U₀ U₂ X) (right : ActionComposite U₁ U₃ Y) :
    CrossRespects i X Y Q T := by
  intro m n r s mn rs
  obtain ⟨a,ma,an⟩ := (left _ _ _).mp mn
  obtain ⟨b,rb,bs⟩ := (right _ _ _).mp rs
  exact (first _ _ _ _ ma rb).trans (second _ _ _ _ an bs)

variable {c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}

theorem CrossBanks.follow (H : ZF V)
    (first : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
      c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁)
    (second : JointBanks w a L W k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₂ U₃) :
    ∃ X Y, CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
      c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' X Y ∧
      ActionComposite U₀ U₂ X ∧ ActionComposite U₁ U₃ Y := by
  obtain ⟨X,l,x⟩ := first.left.thenAction H second.left
  obtain ⟨Y,r,y⟩ := first.right.thenAction H second.right
  refine ⟨X,Y,⟨l,r,?_,first.common.chain second.common x y,first.common₀.chain second.common₀ x x,
    first.common₁.chain second.common₁ y y,first.group₀.chain second.group₀ x x,
    first.group₁.chain second.group₁ y y,first.members.chain second.members x y,
    first.members₀.chain second.members₀ x x,first.members₁.chain second.members₁ y y,
    first.extra₀.chain second.extra₀ x x,first.extra₁.chain second.extra₁ y y⟩,x,y⟩
  intro b bk m n
  rw [x,y]
  exact exists_congr fun _ => and_congr (first.prefixBank _ bk _ _) (second.prefixBank _ bk _ _)

theorem JointBanks.sameLabels
    (pair' : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁) :
    CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ :=
  ⟨pair'.left,pair'.right,pair'.prefixBank,pair'.common,pair'.common₀,pair'.common₁,
    pair'.group₀,pair'.group₁,pair'.members,pair'.members₀,pair'.members₁,pair'.extra₀,pair'.extra₁⟩

theorem JointBanks.follow (H : ZF V)
    (first : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁)
    (second : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₂ U₃) :
    ∃ X Y, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ X Y ∧
      ActionComposite U₀ U₂ X ∧ ActionComposite U₁ U₃ Y := by
  obtain ⟨X,Y,both,x,y⟩ := first.sameLabels.follow H second
  exact ⟨X,Y,both.asJoint,x,y⟩

#print axioms CrossRespects.chain
#print axioms CrossBanks.follow
#print axioms JointBanks.sameLabels
#print axioms JointBanks.follow
end IU4102.Native
