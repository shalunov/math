import IU4102TripleAvoid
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

structure ChartRefinements (w θ F₀ t T u₀ u₁ u₂ x d : V) : Prop where
  vectors : ∃ U₀ U₁ U₂, TableValue T u₀ u₂ x d U₀ ∧ TableValue T u₁ u₂ x d U₁ ∧
    TableValue T u₀ u₁ x d U₂ ∧ JointVectors w θ F₀ t u₀ u₁ u₂ x d U₀ U₁ U₂
  single : ∀ i, i ∈ θ → ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y d ∧ sub d l ∧
    StableBit w F₀ t u₀ u₁ u₂ y l i ∧
    (ForcedBit w F₀ t u₀ u₁ y l i ∨ DeniesBit w F₀ t u₀ u₁ y l i ∧
      (DeniesBit w F₀ t u₀ u₂ y l i ∨ DeniesBit w F₀ t u₁ u₂ y l i))
  group : ∀ U, ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y d ∧ sub d l ∧
    (HoldsOn w y l (AnyHit F₀ t u₀ u₁ U) ∨
      HoldsOn w y l (fun b => ∀ i, i ∈ U → ¬ ChartBit F₀ t u₀ u₁ b i ∧
        (¬ ChartBit F₀ t u₀ u₂ b i ∨ ¬ ChartBit F₀ t u₁ u₂ b i)))

theorem ChartTable.refine (H : ZF V) (hw : omega w) (ad : AD w)
    (table : ChartTable w X θ F₀ t Z' U T)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (gx : maps x w w) (dw : d ∈ w) :
    ChartRefinements w θ F₀ t T u₀ u₁ u₂ x d := by
  refine ⟨table.joint H hw ls gt l r' m gx dw,?_,
    simultaneousAlternative H hw ad ls gt l r' m gx dw⟩
  intro i _
  obtain ⟨y,b,gy,bw,word,db,stable⟩ := stableRefinement H hw ad gx dw F₀ t u₀ u₁ u₂ i
  exact ⟨y,b,gy,bw,word,db,stable,stable.fails (forcedTriangle H hw ls gt l r' m y b i)⟩

theorem ChartRefinements.denial (H : ZF V) (hw : omega w) (ad : AD w)
    (refined : ChartRefinements w θ F₀ t T u₀ u₁ u₂ x d) (iθ : i ∈ θ)
    (prior : RealTests w S) :
    ∃ y l D, maps y w w ∧ l ∈ w ∧ SameWord x y d ∧ sub d l ∧ RealTests w D ∧
      (∀ b, Passes w D b → Passes w S b) ∧
      (∃ b, maps b w w ∧ SameWord y b l ∧ Passes w D b) ∧
      ((∀ b, maps b w w → SameWord y b l → Passes w D b → ChartBit F₀ t u₀ u₁ b i) ∨
       (∀ b, maps b w w → SameWord y b l → Passes w D b →
         ¬ ChartBit F₀ t u₀ u₁ b i ∧ ¬ ChartBit F₀ t u₀ u₂ b i) ∨
       (∀ b, maps b w w → SameWord y b l → Passes w D b →
         ¬ ChartBit F₀ t u₀ u₁ b i ∧ ¬ ChartBit F₀ t u₁ u₂ b i)) := by
  obtain ⟨y,l,gy,lw,word,dl,_,pos|⟨neg,miss|miss⟩⟩ := refined.single i iθ
  · obtain ⟨A,gA,test⟩ := pos
    obtain ⟨D,gD,both'⟩ := intersectTests H hw prior gA
    exact ⟨y,l,D,gy,lw,word,dl,gD,fun b p' => ((both' b).mp p').1,
      passInWord H hw ad gD gy lw,.inl (fun b gb eq p' => test b gb eq ((both' b).mp p').2)⟩
  · obtain ⟨A,gA,test⟩ := HoldsOn.combine H hw neg miss
    obtain ⟨D,gD,both'⟩ := intersectTests H hw prior gA
    exact ⟨y,l,D,gy,lw,word,dl,gD,fun b p' => ((both' b).mp p').1,
      passInWord H hw ad gD gy lw,.inr (.inl (fun b gb eq p' => test b gb eq ((both' b).mp p').2))⟩
  · obtain ⟨A,gA,test⟩ := HoldsOn.combine H hw neg miss
    obtain ⟨D,gD,both'⟩ := intersectTests H hw prior gA
    exact ⟨y,l,D,gy,lw,word,dl,gD,fun b p' => ((both' b).mp p').1,
      passInWord H hw ad gD gy lw,.inr (.inr (fun b gb eq p' => test b gb eq ((both' b).mp p').2))⟩


end IU4102.Native
