import IU4102LockStarts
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



set_option maxHeartbeats 1200000 in
theorem PassingSupply.finitePayloads (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a) (zk : void k)
    (ad : AD w) (ij : succ i j) (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁)
    (tests : RealTests w D') (miss : MissesThroughout w t f p₄ p₅ D') :
    ∃ r l D₀ D₁ D₂, maps r w w ∧ Passes w D' r ∧ TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      PayloadSections w a L W I z o N k u v D' r ∧ PhysicalSections w a L W I z o N k u v p₄ p₅ D' t f D₀ D₁ ∧ PhysicalStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r ∧ Candidates w a L W I z o N k u v p₄ p₅ D' t f D₀ D₁ r ∧ ServicedWindow w a L W I z o N k u v p₄ p₅ D' t f D₀ D₁ r := by
  have prod := pair'.splice.product
  have hw := trees.nats
  obtain ⟨A,ga,choose⟩ := prod.payloadSections H trees num bank ki ia zk ad tests
  obtain ⟨J,gj,both'⟩ := intersectTests H hw ga tests
  refine (supply J A gj ga).elim fun r ex₀ =>
    ex₀.elim fun _ ex₁ => ex₁.elim fun Y₀ ex₂ => ex₂.elim fun Y₁ ex₃ =>
    ex₃.elim fun _ ex₄ => ex₄.elim fun l ex₅ => ex₅.elim fun U₀ ex₆ =>
    ex₆.elim fun U₁ ex₇ => ex₇.elim fun D₀ ex₈ => ex₈.elim fun D₁ ex₉ =>
    ex₉.elim fun D₂ supplied => ?_
  let raw := supplied.2.2.2.2
  let sides := raw.2.2.2.2.2
  let tri := sides.2.2.2.2.2.2.2.2.1
  have left := sides.1.throughSplit H trees.height ij ia
  have right' := sides.2.1.throughSplit H trees.height ij ia
  obtain ⟨pa,pd⟩ := (both' r).mp supplied.2.2.1
  have sections := choose r supplied.1 pa
  have start := IndependentChart.physicalStart H trees num bank chart mask pair' ki ia zk raw.2.1 raw.2.2.1 left right'
  have move := sections.transport H trees num bank chart mask pair' ki ia zk ad tests miss raw.2.1 raw.2.2.1 left right'
  have choices := sections.candidates H trees num bank chart mask pair' ki ia zk ad tests miss raw.2.1 raw.2.2.1 left right'
  exact ⟨r,l,D₀,D₁,D₂,supplied.1,pd,tri,sections,move,start,choices,
    choices.request H trees pair'.graphs (trees.height.1 _ ia _ (succMem ki)) zk⟩


end IU4102.Native
