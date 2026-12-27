import IU4102LastRowCoverage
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


def FiniteDisagreement (w X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D : V) (priv₀ priv₁ : Prop) : Prop :=
  ∀ H₀ H₁ H₂, history w H₀ → history w H₁ → history w H₂ →
    ∃ x d, PhysicalWindow w O u₀ u₁ u₂ D₀ D₁ D₂ H₀ H₁ H₂ x d ∧
    ∀ S₀ S₁, RealTests w S₀ → RealTests w S₁ →
    ∀ y l, maps y w w → l ∈ w → SameWord x y d → sub d l →
    ∃ r x₀ x₁ x₂ s, maps r w w ∧ SameWord y r l ∧
      Passes w S r ∧ Passes w S₀ r ∧ Passes w S₁ r ∧ FreeColumns w I z o r ∧
      val u₀ r x₀ ∧ val u₁ r x₁ ∧ val u₂ r x₂ ∧ maps s w w ∧
      Passes w D s ∧ val p₄ s x₀ ∧ val p₅ s x₁ ∧
      (MatchesRead O H₀ D₀ x₀ ∧ MatchesRead O H₁ D₁ x₁ ∧ MatchesRead O H₂ D₂ x₂) ∧
      JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      x₀ x₁ x₂ priv₀ priv₁ ∧
      ¬ Observed t f x₀ x₁ ∧ (¬ Observed t f x₀ x₂ ∨ ¬ Observed t f x₁ x₂)

theorem ThreeTestObstruction.finiteFailure
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (obs : ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁)
    (gt : graph t (el X) (cls (el X) (meet R a))) (gf : fam f (cls (el X) (meet R a)))
    (cov : DirectCoverage w D p₄ p₅ u₀ u₁) :
    FiniteDisagreement w X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D priv₀ priv₁ := by
  obtain ⟨S₂,g₂,read⟩ := cov
  intro H₀ H₁ H₂ h₀' h₁' h₂'
  obtain ⟨x,d,window,nxt⟩ := obs.refine H₀ H₁ H₂ h₀' h₁' h₂'
  refine ⟨x,d,window,?_⟩
  intro S₀ S₁ a₀ a₁ y l gy lw xy dl
  obtain ⟨r,x₀,x₁,x₂,_,_,_,gr,yr,pr,pr₀,pr₁,pr₂,free,l₀,l₁,l₂,_,_,_,phys,split,_⟩ :=
    nxt S₀ S₁ S₂ a₀ a₁ g₂ y l gy lw xy dl
  obtain ⟨s,b,c,gs,ps,rb,rc,sb,sc⟩ := read r gr pr₂
  have eb := unique ch.left.chart rb l₀
  have ec := unique ch.right.chart rc l₁
  subst b; subst c
  have not₀₁ : ¬ Observed t f x₀ x₁ := fun yes => obs.miss s gs ps ⟨x₀,x₁,sb,sc,yes⟩
  refine ⟨r,x₀,x₁,x₂,s,gr,yr,pr,pr₀,pr₁,free,l₀,l₁,l₂,gs,ps,sb,sc,phys,split,not₀₁,?_⟩
  by_cases yes : Observed t f x₀ x₂
  · exact .inr fun other => not₀₁ (observedJoin gt gf yes other)
  exact .inl yes

theorem noJointAgreement (H : ZF V) (hw : omega w) (ad : AD w)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (gt : graph t (el X) (cls (el X) (meet R a))) (gf : fam f (cls (el X) (meet R a)))
    (miss : ResidualMiss w t f u₀ u₁) :
    ¬ (ResidualHit w t f u₀ u₂ ∧ ResidualHit w t f u₁ u₂) := by
  obtain ⟨S₂,tests,read⟩ := miss
  rintro ⟨⟨S₀,ga,left⟩,⟨S₁,gb,right'⟩⟩
  obtain ⟨U,gu,ok⟩ := threeTests H hw ga gb tests
  obtain ⟨r,gr,pr⟩ := passRealTests H hw ad gu
  obtain ⟨a₀,a₁,a₂⟩ := (ok r).mp pr
  obtain ⟨x₀,rx₀⟩ := total ch.left.chart gr
  obtain ⟨x₁,rx₁⟩ := total ch.right.chart gr
  obtain ⟨x₂,rx₂⟩ := total ch.mid.chart gr
  exact read r gr a₂ ⟨x₀,x₁,rx₀,rx₁,observedJoin gt gf
    ((left r gr a₀).read ⟨ch.left.chart,ch.mid.chart⟩ rx₀ rx₂)
    ((right' r gr a₁).read ⟨ch.right.chart,ch.mid.chart⟩ rx₁ rx₂)⟩

end IU4102.Native
