import IU4102ThreeTestObstruction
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


theorem PatternComparison.bounded (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (ka : sub k a)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a))) (fi : val F₀ n f)
    (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (comp : PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂) (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) :
    ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ := by
  obtain ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,ch,win⟩ := comp.compare D₀ D₁ D₂ seed
  obtain ⟨m₀,m₁,m₂,pb⟩ := ch.pullbacks H hw num bank chart mask ka pair' seed
  exact ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,
    win.obstruction ch ls gt fi test pair'.graphs pb tests miss⟩

theorem FixedDiagram.boundedComparison (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (cut : ComeagerCut w I z o N X R t a f b) (kj : k ∈ b)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ls : MapList X R a θ F₀) (fi : val F₀ n f)
    (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x)) :
    ∃ D, RealTests w D ∧ MissesThroughout w t f p₄ p₅ D ∧
    ∀ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ (priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop),
      PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃ →
    ∀ D₀ D₁ D₂, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ →
    ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ := by
  obtain ⟨D,tests,miss⟩ := data.independentDisagreement H hw ha lad tw ad obs zz tr num bank chart mask
    cut kj gt rt (ls.2 n f fi) pair'
  refine ⟨D,tests,miss,?_⟩
  intro i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ _ _ _ _ _ _ comp D₀ D₁ D₂ seed
  exact comp.bounded H hw num bank chart mask (ha.1 k (subOfLe ha cut.1 k kj)) pair' ls gt fi
    test seed tests miss

end IU4102.Native
