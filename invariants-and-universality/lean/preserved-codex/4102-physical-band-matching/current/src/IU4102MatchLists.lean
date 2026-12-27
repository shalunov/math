import IU4102MatchDouble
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

set_option maxHeartbeats 1400000 in
theorem PassingSupply.beforeFreeze (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w) (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (left : fam G₀ (el w)) (right' : fam G₁ (el w)) :
    ∃ l D₀ D₁ D₂, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧ AvoidRoster w k G₀ D₀ ∧ AvoidRoster w k G₁ D₁ := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨A,ga,read⟩ := pair'.strengthenLists H trees.nats trees.height num bank chart mask
    ka zk tests left right'
  have miss' : MissesThroughout w t f p₄ p₅ A := by
    intro r gr pass
    obtain ⟨Y,ry⟩ := total pair'.graphs.1 gr
    obtain ⟨Z,rz⟩ := total pair'.graphs.2 gr
    exact miss r gr (((read _ _ _ ry rz).mp pass).1)
  have prod := pair'.splice.product
  obtain ⟨A',ga',patch⟩ := prod.patchTests H trees.nats ad num ga
  have miss'' : MissesThroughout w t f p₄ p₅ A' :=
    fun x gx pass => miss' x gx (patch.passes H trees.nats prod gx pass)
  obtain ⟨r,l,D₀,D₁,D₂,_,_,tri,_,_,start,choices,_⟩ :=
    supply.finitePayloads H trees num bank chart mask pair' ki ia zk ad ij ga' miss''
  have selection := choices.select H trees num bank chart mask pair' ka zk start
  have step := selection.cofinal H trees zz tr zk ki ij ia height num bank chart
    mask pair' tri.first tri.second patch
  have hit := step.fuse H trees num bank chart pair' ((chart.space _).mp tri.seed.in₀)
    ((chart.space _).mp tri.seed.in₁) ad ka tri.beginOuter
  exact ⟨l,D₀,D₁,D₂,tri,hit.retain H trees ka zk read⟩

def RosterTriangle (w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f : V) : Prop :=
  ∀ G₀ G₁, fam G₀ (el w) → fam G₁ (el w) →
    ∃ U₀ U₁, OmissionTest w k V₀ G₀ U₀ ∧ OmissionTest w k V₂ G₁ U₁ ∧
    ∃ l D₀ D₁ D₂, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      MovesOnBoth w a L W I z o N X k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ U₀ D₀ D₂ ∧
      JointService w a L W I z o N k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ U₁ D₁ D₂ ∧
      ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D D₀ D₁ D₂ ∧
      ¬ (HitsThroughout w t f V₀ V₁ U₀ ∧ HitsThroughout w t f V₂ V₃ U₁)

end IU4102.Native
