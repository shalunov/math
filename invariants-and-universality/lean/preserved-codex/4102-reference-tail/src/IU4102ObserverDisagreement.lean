import IU4102FinalSplit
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


structure SplitTests (w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D : V) : Prop where
  tests : RealTests w D
  independent : MissesThroughout w t f p₄ p₅ D
  everySeed :
    ∀ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ (priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop),
      PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃ →
    ∀ D₀ D₁ D₂, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ →
    ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁
  last : succ k a → ∀ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ (priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop),
      succ k i → succ i j → PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃ →
    ∃ D₀ D₁ D₂, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ ∧
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ ∧
      DirectCoverage w D p₄ p₅ u₀ u₁ ∧ ResidualMiss w t f u₀ u₁ ∧
      ¬ (ResidualHit w t f u₀ u₂ ∧ ResidualHit w t f u₁ u₂) ∧
      FiniteDisagreement w X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D priv₀ priv₁

structure ObserverDisagreement (w a L W X O R B E I z o N θ F₀ t T S p u v J : V) : Prop where
  ranks : graph J (el θ) (fun b => le b a)
  least : ∀ n f b, val F₀ n f → (val J n b ↔ ComeagerCut w I z o N X R t a f b)
  split : ∀ k, k ∈ a → ∃ S' g p₄ p₅,
    (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
    IndependentChart w X p u v S' g p₄ p₅ ∧
    (∀ D₀ D₁, (∃ r, val p₄ r D₀ ∧ val p₅ r D₁) ↔ D₀ ∈ X ∧ D₁ ∈ X ∧ RawBelow D₀ D₁ k) ∧
    IndexWindows w a L W p₄ p₅ ∧
    ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D,
      SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D

theorem FixedDiagram.observerDisagreement (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ls : MapList X R a θ F₀) (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x)) (T : V) :
    ∃ J, ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J := by
  obtain ⟨J,gj,ej⟩ := data.observerComeagerCuts H hw ha num bank chart gt rt ls
  refine ⟨J,gj,ej,?_⟩
  intro k ka
  obtain ⟨S',mask⟩ := headMask H w I z o N k
  obtain ⟨g,p₄,p₅,pair'⟩ := independentChart H chart prod S'
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  refine ⟨S',g,p₄,p₅,mask,pair',pair'.coverage H hw num bank chart mask (ha.1 k ka),
    pair'.indexWindows H num bank trees chart mask (ha.1 k ka),?_⟩
  intro n f b fi nb kb
  have cut := (ej n f b fi).mp nb
  obtain ⟨D,tests,miss,all'⟩ := data.boundedComparison (T := T) H hw ha lad tw ad obs zz tr
    num bank chart mask cut kb gt rt pair' ls fi test
  refine ⟨D,tests,miss,all',?_⟩
  intro top i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ _ _ _ _ _ _ ki ij comp
  exact data.finalSplit H hw ha lad tw ad num bank chart mask top gt pair' ls fi test ki ij comp tests miss

end IU4102.Native
