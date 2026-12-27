import IU4102PhysicalPullback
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


structure ThreePullbacks (w p₄ p₅ u₀ u₁ u₂ m₀ m₁ m₂ : V) : Prop where
  left : PairPullback w p₄ p₅ u₀ u₂ m₀
  right : PairPullback w p₄ p₅ u₁ u₂ m₁
  outer : PairPullback w p₄ p₅ u₀ u₁ m₂

theorem ThreeCharts.pullbacks (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (ka : sub k a)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂) :
    ∃ m₀ m₁ m₂, ThreePullbacks w p₄ p₅ u₀ u₁ u₂ m₀ m₁ m₂ := by
  have left : ∀ x D T, val u₀ x D → val u₂ x T → RawBelow D T k :=
    fun _ _ _ l m => ((ch.left.before H l).symm.trans seed.left.1).trans (ch.mid.before H m)
  have right' : ∀ x D T, val u₁ x D → val u₂ x T → RawBelow D T k :=
    fun _ _ _ r' m => ((ch.right.before H r').symm.trans seed.right.1).trans (ch.mid.before H m)
  have outer : ∀ x D T, val u₀ x D → val u₁ x T → RawBelow D T k := by
    intro x D T xd xt
    obtain ⟨b,xb⟩ := total ch.mid.chart (typed ch.left.chart xd).1
    exact (left x D b xd xb).trans (right' x T b xt xb).symm
  obtain ⟨m₀,l⟩ := pair'.pullback H hw num bank chart mask ka ⟨ch.left.chart,ch.mid.chart⟩ left
  obtain ⟨m₁,r'⟩ := pair'.pullback H hw num bank chart mask ka ⟨ch.right.chart,ch.mid.chart⟩ right'
  obtain ⟨m₂,o'⟩ := pair'.pullback H hw num bank chart mask ka ⟨ch.left.chart,ch.right.chart⟩ outer
  exact ⟨m₀,m₁,m₂,l,r',o'⟩

def PulledTest (m D r : V) (w : V) : Prop := ∃ y, val m r y ∧ Passes w D y

def MeetsByIndex (w a L W p₄ p₅ D x y : V) : Prop :=
  ∃ r u v, maps r w w ∧ Passes w D r ∧ val p₄ r u ∧ val p₅ r v ∧
    Reindexed w a L W x u ∧ Reindexed w a L W y v

theorem PairPullback.meets (H : ZF V) (trees : AddressTrees w a L W)
    (space : ∀ x, x ∈ X ↔ RawAddressData w a x)
    (ch : RawChart w X p₄ p₅)
    (pb : PairPullback w p₄ p₅ u₀ u₁ m)
    (l : val u₀ r x) (r' : val u₁ r y) (pass : PulledTest m D r w) :
    MeetsByIndex w a L W p₄ p₅ D x y := by
  obtain ⟨s,rs,ps⟩ := pass
  obtain ⟨sx,sy⟩ := pb.pull r s x y rs l r'
  exact ⟨s,x,y,(typed pb.fn rs).2,ps,sx,sy,
    Reindexed.refl H trees ((space x).mp (typed ch.1 sx).2),
    Reindexed.refl H trees ((space y).mp (typed ch.2 sy).2)⟩

theorem ThreePullbacks.tests (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (pair' : RawChart w X p₄ p₅) (pb : ThreePullbacks w p₄ p₅ u₀ u₁ u₂ m₀ m₁ m₂)
    (l : val u₀ r x₀) (r' : val u₁ r x₁) (m : val u₂ r x₂)
    (s₀' : val m₀ r s₀) (s₁' : val m₁ r s₁) (s₂' : val m₂ r s₂) (t f : V) :
    (PairHit t f p₄ p₅ s₀ ↔ Observed t f x₀ x₂) ∧
    (PairHit t f p₄ p₅ s₁ ↔ Observed t f x₁ x₂) ∧
    (PairHit t f p₄ p₅ s₂ ↔ Observed t f x₀ x₁) := by
  have left : RawChart w X u₀ u₂ := ⟨ch.left.chart,ch.mid.chart⟩
  have right' : RawChart w X u₁ u₂ := ⟨ch.right.chart,ch.mid.chart⟩
  have outer : RawChart w X u₀ u₁ := ⟨ch.left.chart,ch.right.chart⟩
  exact ⟨(pb.left.test pair' left s₀' t f).trans
      ⟨fun hit => hit.read left l m,fun ok => ⟨x₀,x₂,l,m,ok⟩⟩,
    (pb.right.test pair' right' s₁' t f).trans
      ⟨fun hit => hit.read right' r' m,fun ok => ⟨x₁,x₂,r',m,ok⟩⟩,
    (pb.outer.test pair' outer s₂' t f).trans
      ⟨fun hit => hit.read outer l r',fun ok => ⟨x₀,x₁,l,r',ok⟩⟩⟩

end IU4102.Native
