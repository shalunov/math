import IU4102ChartRefinements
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

structure ComparisonWindow (w a L W X O R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S : V) (priv₀ priv₁ : Prop) : Prop where
  avoid : TripleAvoid w B E k c₀ c₁ c₃ c₄ u₀ u₁ u₂
  refined : ∀ x d, maps x w w → d ∈ w → ChartRefinements w θ F₀ t T u₀ u₁ u₂ x d
  all : ∀ y x₀ x₁ x₂, val u₀ y x₀ → val u₁ y x₁ → val u₂ y x₂ → Passes w S y →
    JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      x₀ x₁ x₂ priv₀ priv₁ ∧
    ∀ i f, val F₀ i f → ReindexTriangle w a L W t f x₀ x₁ x₂
  physical : ∀ H₀ H₁ H₂, history w H₀ → history w H₁ → history w H₂ →
    ∃ x d, PhysicalWindow w O u₀ u₁ u₂ D₀ D₁ D₂ H₀ H₁ H₂ x d ∧
    ∀ S₀ S₁ S₂, RealTests w S₀ → RealTests w S₁ → RealTests w S₂ →
      ∃ D, RealTests w D ∧
        (∀ y, Passes w D y ↔ Passes w S y ∧ Passes w S₀ y ∧ Passes w S₁ y ∧ Passes w S₂ y) ∧
        ∀ y l, maps y w w → l ∈ w → SameWord x y d → sub d l →
          ∃ b x₀ x₁ x₂, maps b w w ∧ SameWord y b l ∧ Passes w D b ∧
            val u₀ b x₀ ∧ val u₁ b x₁ ∧ val u₂ b x₂ ∧
            (MatchesRead O H₀ D₀ x₀ ∧ MatchesRead O H₁ D₁ x₁ ∧ MatchesRead O H₂ D₂ x₂) ∧
            JointSplit X R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      x₀ x₁ x₂ priv₀ priv₁

theorem ThreeCharts.comparison (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (ad : AD w) (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃) (ki : succ k i) (ij : succ i j)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (table : ChartTable w X θ F₀ t Z' U T)
    (tests : RealTests w S) (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) :
    ComparisonWindow w a L W X O R B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S priv₀ priv₁ := by
  refine ⟨ch.avoid H data hw ha lad tw num ka seed,
    fun _ _ gx dw => table.refine H hw ad ls gt ch.left.chart ch.right.chart ch.mid.chart gx dw,?_,?_⟩
  · intro y x₀ x₁ x₂ l r' m ok
    have free := (test y (typed ch.left.chart l).1).mp ok
    exact ⟨ch.compare H data hw ha lad tw num ka ki ij pat seed l r' m free,
      fun i f fi => data.reindexTriangle H hw ha lad tw gt rt (ls.2 i f fi) x₀ x₁ x₂⟩
  intro H₀ H₁ H₂ a₀ a₁ a₂
  obtain ⟨x,d,win⟩ := ch.physical H data hw num obs ka seed a₀ a₁ a₂
  refine ⟨x,d,win,?_⟩
  intro S₀ S₁ S₂ g₀ g₁ g₂
  obtain ⟨U',gU,eu⟩ := threeTests H hw g₀ g₁ g₂
  obtain ⟨D,gD,ed⟩ := intersectTests H hw tests gU
  refine ⟨D,gD,fun b => (ed b).trans (and_congr Iff.rfl (eu b)),?_⟩
  intro y l gy lw xy dl
  obtain ⟨b,gb,yb,ok⟩ := passInWord H hw ad gD gy lw
  obtain ⟨x₀,v₀⟩ := total ch.left.chart gb
  obtain ⟨x₁,v₁⟩ := total ch.right.chart gb
  obtain ⟨x₂,v₂⟩ := total ch.mid.chart gb
  exact ⟨b,x₀,x₁,x₂,gb,yb,ok,v₀,v₁,v₂,
    win.2.2.2.2.2 b x₀ x₁ x₂ v₀ v₁ v₂ (xy.trans (yb.cut dl)),
    ch.compare H data hw ha lad tw num ka ki ij pat seed v₀ v₁ v₂
      ((test b gb).mp ((ed b).mp ok).1)⟩


end IU4102.Native
