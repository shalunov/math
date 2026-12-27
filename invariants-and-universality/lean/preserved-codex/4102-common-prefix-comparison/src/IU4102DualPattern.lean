import IU4102OuterFork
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

structure DualPattern (w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ : V)
    (priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop) : Prop where
  parts : MiddleParts w a L W k c₀ c₁ c₂
  grid : CrossProjections w a L W i p₀ p₁
  out₀ : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀
  out₁ : PairSide w a L W k i j c₄ p₃ q₃ e₃ priv₁ local₁
  mid₀ : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂
  mid₁ : PairSide w a L W k i j c₁ p₁ q₁ e₁ True local₃

theorem AddressTrees.dualPattern (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (k i j : V) (priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop) :
    ∃ c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃, 
    DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃ := by
  obtain ⟨c₀,c₁,c₂,parts⟩ := trees.middleParts H ad k
  obtain ⟨p₀,p₁,grid⟩ := trees.middleGrid H ad i
  obtain ⟨c₃,p₂,q₂,e₂,l⟩ := trees.pairSide H ad k i j priv₀ local₀
  obtain ⟨c₄,p₃,q₃,e₃,r'⟩ := trees.pairSide H ad k i j priv₁ local₁
  obtain ⟨_,_,q₀,e₀,m⟩ := trees.pairSide H ad k i j True local₂
  obtain ⟨_,_,q₁,e₁,n⟩ := trees.pairSide H ad k i j True local₃
  exact ⟨c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,parts,grid,l,r',
    ⟨parts.left,grid.left,m.sharedClasses,m.extra⟩,
    ⟨parts.right,grid.right,n.sharedClasses,n.extra⟩⟩

structure TripleLabels (w c₀ c₁ c₃ c₄ f g₀ g₁ h₀ h₁ : V) : Prop where
  colours : ThreeInjections w f g₀ g₁
  left : WingLabels w c₃ c₀ f g₀ h₀
  right : WingLabels w c₄ c₁ f g₁ h₁
  disjoint : ApartRows h₀ h₁

theorem DualPattern.tripleLabels (H : ZF V) (hw : omega w) (ad : AD w)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) :
    ∃ f g₀ g₁ h₀ h₁, TripleLabels w c₀ c₁ c₃ c₄ f g₀ g₁ h₀ h₁ := by
  obtain ⟨f,g₀,g₁,col⟩ := threeInjections H hw ad
  obtain ⟨h₀,l⟩ := wingLabels H pat.out₀.common pat.mid₀.common col.first col.second
    col.i₀ col.i₁ col.sep₀₁
  obtain ⟨h₁,r'⟩ := wingLabels H pat.out₁.common pat.mid₁.common col.first col.third
    col.i₀ col.i₂ col.sep₀₂
  exact ⟨f,g₀,g₁,h₀,h₁,col,l,r',l.apart r' col pat.parts.between⟩


end IU4102.Native
