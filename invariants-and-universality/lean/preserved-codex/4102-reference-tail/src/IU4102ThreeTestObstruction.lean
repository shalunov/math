import IU4102ThreePullbacks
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


def HitsThroughout (w t f l r D : V) : Prop :=
  ∀ s, maps s w w → Passes w D s → PairHit t f l r s

def MissesThroughout (w t f l r D : V) : Prop :=
  ∀ s, maps s w w → Passes w D s → ¬ PairHit t f l r s

def ReachesThree (w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D x₀ x₁ x₂ : V) : Prop :=
  MeetsByIndex w a L W V₀ V₁ U₀ x₀ x₂ ∧
  MeetsByIndex w a L W V₂ V₃ U₁ x₁ x₂ ∧
  MeetsByIndex w a L W p₄ p₅ D x₀ x₁

theorem ReindexTriangle.incompatible
    (tri : ReindexTriangle w a L W t f x₀ x₁ x₂)
    (l : RawChart w X V₀ V₁) (r' : RawChart w X V₂ V₃)
    (agree₀ : HitsThroughout w t f V₀ V₁ U₀) (agree₁ : HitsThroughout w t f V₂ V₃ U₁)
    (miss : MissesThroughout w t f p₄ p₅ D) :
    ¬ ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D x₀ x₁ x₂ := by
  rintro ⟨⟨r₀,y₀,z₀,gr₀,pass₀,v₀,w₀,xy₀,xz₀⟩,
    ⟨r₁,y₁,z₁,gr₁,pass₁,v₁,w₁,xy₁,xz₁⟩,⟨r₂,y₂,z₂,gr₂,pass₂,v₂,w₂,xy₂,xz₂⟩⟩
  have ea₀₂ := (agree₀ r₀ gr₀ pass₀).read l v₀ w₀
  have ea₁₂ := (agree₁ r₁ gr₁ pass₁).read r' v₁ w₁
  have ea₀₁ := (tri y₀ z₀ y₁ z₁ y₂ z₂ xy₀ xz₀ xy₁ xz₁ xy₂ xz₂).1 ea₀₂ ea₁₂
  exact miss r₂ gr₂ pass₂ ⟨y₂,z₂,v₂,w₂,ea₀₁⟩

structure ThreeTestObstruction (w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D : V) (priv₀ priv₁ : Prop) : Prop where
  comparison : ComparisonWindow w a L W X O R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S priv₀ priv₁
  projections : ThreePullbacks w p₄ p₅ u₀ u₁ u₂ m₀ m₁ m₂
  dense : RealTests w D
  miss : MissesThroughout w t f p₄ p₅ D
  refine : ∀ H₀ H₁ H₂, history w H₀ → history w H₁ → history w H₂ →
    ∃ x d, PhysicalWindow w O u₀ u₁ u₂ D₀ D₁ D₂ H₀ H₁ H₂ x d ∧
    ∀ S₀ S₁ S₂, RealTests w S₀ → RealTests w S₁ → RealTests w S₂ →
    ∀ y l, maps y w w → l ∈ w → SameWord x y d → sub d l →
    ∃ r x₀ x₁ x₂ s₀ s₁ s₂, maps r w w ∧ SameWord y r l ∧
      Passes w S r ∧ Passes w S₀ r ∧ Passes w S₁ r ∧ Passes w S₂ r ∧ FreeColumns w I z o r ∧
      val u₀ r x₀ ∧ val u₁ r x₁ ∧ val u₂ r x₂ ∧ val m₀ r s₀ ∧ val m₁ r s₁ ∧ val m₂ r s₂ ∧
      (MatchesRead O H₀ D₀ x₀ ∧ MatchesRead O H₁ D₁ x₁ ∧ MatchesRead O H₂ D₂ x₂) ∧
      JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      x₀ x₁ x₂ priv₀ priv₁ ∧
      (PairHit t f p₄ p₅ s₀ ↔ Observed t f x₀ x₂) ∧
      (PairHit t f p₄ p₅ s₁ ↔ Observed t f x₁ x₂) ∧
      (PairHit t f p₄ p₅ s₂ ↔ Observed t f x₀ x₁) ∧
      (PairHit t f p₄ p₅ s₀ → PairHit t f p₄ p₅ s₁ → ¬ Passes w D s₂) ∧
      ∀ V₀ V₁ V₂ V₃ U₀ U₁, RawChart w X V₀ V₁ → RawChart w X V₂ V₃ →
      RealTests w U₀ → RealTests w U₁ → HitsThroughout w t f V₀ V₁ U₀ → HitsThroughout w t f V₂ V₃ U₁ →
      ¬ ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D x₀ x₁ x₂

theorem ComparisonWindow.obstruction (win : ComparisonWindow w a L W X O R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S priv₀ priv₁)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a))) (fi : val F₀ n f)
    (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (pair' : RawChart w X p₄ p₅) (pb : ThreePullbacks w p₄ p₅ u₀ u₁ u₂ m₀ m₁ m₂)
    (gd : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) :
    ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ := by
  refine ⟨win,pb,gd,miss,?_⟩
  intro H₀ H₁ H₂ h₀' h₁' h₂'
  obtain ⟨x,d,window,refine'⟩ := win.physical H₀ H₁ H₂ h₀' h₁' h₂'
  refine ⟨x,d,window,?_⟩
  intro S₀ S₁ S₂ a₀ a₁ a₂ y l gy lw xy dl
  obtain ⟨U',_,read,meet'⟩ := refine' S₀ S₁ S₂ a₀ a₁ a₂
  obtain ⟨r,x₀,x₁,x₂,gr,yr,ok,left,right',mid,phys,split⟩ := meet' y l gy lw xy dl
  obtain ⟨pr,pr₀,pr₁,pr₂⟩ := (read r).mp ok
  obtain ⟨s₀,rs₀⟩ := total pb.left.fn gr
  obtain ⟨s₁,rs₁⟩ := total pb.right.fn gr
  obtain ⟨s₂,rs₂⟩ := total pb.outer.fn gr
  obtain ⟨ea,eb,ec⟩ := pb.tests ch pair' left right' mid rs₀ rs₁ rs₂ t f
  have tri := (win.all r x₀ x₁ x₂ left right' mid pr).2 n f fi
  refine ⟨r,x₀,x₁,x₂,s₀,s₁,s₂,gr,yr,pr,pr₀,pr₁,pr₂,(test r gr).mp pr,left,right',mid,
    rs₀,rs₁,rs₂,phys,split,ea,eb,ec,?_,?_⟩
  · intro hit₀ hit₁ pass
    exact miss s₂ (typed pb.outer.fn rs₂).2 pass
      (ec.mpr (observedJoin gt (ls.2 n f fi) (ea.mp hit₀) (eb.mp hit₁)))
  intro _ _ _ _ _ _ l' r' _ _ hit₀ hit₁
  exact tri.incompatible l' r' hit₀ hit₁ miss

end IU4102.Native
