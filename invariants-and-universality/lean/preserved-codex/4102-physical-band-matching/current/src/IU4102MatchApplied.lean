import IU4102MatchBandTriangle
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

variable {P' : V}

def MatchedBands (w a L W X O R B E I z o N θ F₀ t T S p u v J : V) : Prop :=
  ∀ k, k ∈ a → ∃ S' g p₄ p₅, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
    IndependentChart w X p u v S' g p₄ p₅ ∧
    ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D, SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D ∧
      ∀ priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop, ∃ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃,
        succ k i ∧ succ i j ∧ PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃ ∧
        OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ ∧ OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ ∧
        (i ∈ a → ∃ l D₀ D₁ D₂, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ TwoBands w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
          Passage w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ D t f ∧
          (void k → ∃ A, RealTests w A ∧ ¬ BandTests w i j c₀ V₁ A ∧
            ∀ Z, ¬ MeetsByIndex w a L W V₀ V₁ A D₀ Z)) ∧
        (void k → i ∈ a → a = j ∨ succ j a → BandTriangle w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f)

theorem PassingSupply.paired (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (prod : StreamProduct w u v) (ad : AD w) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃) (tests : RealTests w D) (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) :
    ∃ l D₀ D₁ D₂, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ TwoBands w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      Passage w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ D t f ∧
      (void k → ∃ A, RealTests w A ∧ ¬ BandTests w i j c₀ V₁ A ∧
        ∀ Z, ¬ MeetsByIndex w a L W V₀ V₁ A D₀ Z) := by
  refine (supply D D tests tests).elim fun _ ex₀ =>
    ex₀.elim fun _ ex₁ => ex₁.elim fun _ ex₂ => ex₂.elim fun _ ex₃ =>
    ex₃.elim fun _ ex₄ => ex₄.elim fun l ex₅ => ex₅.elim fun _ ex₆ =>
    ex₆.elim fun _ ex₇ => ex₇.elim fun D₀ ex₈ => ex₈.elim fun D₁ ex₉ =>
    ex₉.elim fun D₂ supplied => ?_
  let sides := supplied.2.2.2.2.2.2.2.2.2
  let tri := sides.2.2.2.2.2.2.2.2.1
  refine ⟨l,D₀,D₁,D₂,tri,tri.twoBands H trees num bank chart prod ad ki ij ia pat left right',
    sides.2.2.2.2.2.2.2.2.2.1,?_⟩
  intro zk
  have ka := trees.height.1 _ ia _ (succMem ki)
  have rd := (chart.space _).mp tri.seed.in₀
  obtain ⟨A,ga,no⟩ := left.afterFreeze H trees.nats num bank chart ka zk ki ij pat.out₀ pat.mid₀ rd
  refine ⟨A,ga,?_,no⟩
  intro band
  have srv := band.service H trees num bank chart ki ij ia pat.out₀ pat.mid₀
    tri.bothSides.1 tri.seed.left left
  exact no D₂ (srv.fuse H trees num bank chart prod ad rd ((chart.space _).mp tri.seed.in₂)
    tri.firstMiddle left.toFullTypedChart)

end IU4102.Native
