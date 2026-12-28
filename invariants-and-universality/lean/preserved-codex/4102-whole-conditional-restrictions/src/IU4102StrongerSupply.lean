import IU4102FusionStrongerTest
import IU4102PassingSupply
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

/-- Require the independent endpoint to pass the stronger tests while
retaining the same three charts and the middle extensions. -/
theorem PassingSupply.strengthened (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄
      p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁)
    (tests : RealTests w D') (miss : MissesThroughout w t f p₄ p₅ D')
    (strong : ∀ r, Passes w D' r → Passes w D r) :
    PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄
      p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D' p priv₀ priv₁ := by
  intro U₀ U₁ joint back
  obtain ⟨U,gu,read⟩ := intersectTests H trees.nats joint tests
  obtain ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr,gb,ok,pb,_,rd,rr,post,jl,left,right',
    mid,seed,ext',rest,privA,privB,tri,_,f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,charts,ob,more⟩ :=
    supply U U₁ gu back
  obtain ⟨pr,pd⟩ := (read r).mp ok
  have ka := trees.height.1 i ia k (succMem ki)
  exact ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr,gb,pr,pb,pd,rd,rr,post,jl,left,right',
    mid,seed,ext',rest,privA,privB,tri,
    tri.outer.passage H trees.nats ad num bank chart pair' ka ia ki ij jl tests miss,
    f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,charts,ob.strengthen tests strong,more⟩

#print axioms PassingSupply.strengthened

end IU4102.Native
