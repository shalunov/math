import IU4102ComparisonWindow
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

structure PatternComparison (w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ : V)
    (priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop) : Prop where
  pattern : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃
  inhabited : ∃ D, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D D D
  extend : ∀ D₀ D₁ D₂, OuterSeed X B E k i j c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ D₂ →
    ∃ D, MiddleRealization w a k c₂ D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D ∧
      TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D
  compare : ∀ D₀ D₁ D₂, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ →
    ∃ f g₀ g₁ h₀ h₁ u₀ u₁ u₂, ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ComparisonWindow w a L W X O R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S priv₀ priv₁

theorem DualPattern.comparison (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (ad : AD w) (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃) (ki : succ k i) (ij : succ i j)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (table : ChartTable w X θ F₀ t Z' U T)
    (tests : RealTests w S) (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) :
    PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃ := by
  refine ⟨pat,data.initialTriple H hw ha lad tw ka ki ij pat,
    fun _ _ _ ends => pat.extendOuter H data hw ha lad tw ka ki ends,?_⟩
  intro D₀ D₁ D₂ seed
  obtain ⟨f,g₀,g₁,h₀,h₁,u₀,u₁,u₂,ch⟩ := pat.charts H data hw num ad seed
  exact ⟨f,g₀,g₁,h₀,h₁,u₀,u₁,u₂,ch,ch.comparison H data hw ha lad tw num ka ad obs
    ki ij ls gt rt table tests test pat seed⟩

def FullComparison (w a L W X O R B E I z o θ F₀ t T S : V) : Prop :=
  ∀ k, k ∈ a → ∀ priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop,
    ∃ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃, succ k i ∧ succ i j ∧
      PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃

theorem FixedDiagram.fullComparison (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o)
    (ad : AD w) (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (table : ChartTable w X θ F₀ t Z' U T)
    (tests : RealTests w S) (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x)) :
    FullComparison w a L W X O R B E I z o θ F₀ t T S := by
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  intro k ka priv₀ priv₁ local₀ local₁ local₂ local₃
  obtain ⟨i,ki⟩ := adjunction H k k
  obtain ⟨j,ij⟩ := adjunction H i i
  obtain ⟨c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,pat⟩ :=
    trees.dualPattern H ad k i j priv₀ priv₁ local₀ local₁ local₂ local₃
  exact ⟨i,j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ki,ij,
    pat.comparison H data hw ha lad tw num ka ad obs ki ij ls gt rt table tests test⟩


end IU4102.Native
