import IU4102MatchLists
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
theorem PassingSupply.rosterTriangle (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w) (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (gf : fam f (cls (el X) (meet R a))) :
    RosterTriangle w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have slots₀ : SlotOpenness w k V₀ := fun _ _ _ tw' read =>
    left.slot H trees.nats num bank chart ka zk ki ij pat.out₀ pat.mid₀ tw' read
  have slots₁ : SlotOpenness w k V₂ := fun _ _ _ tw' read =>
    right'.slot H trees.nats num bank chart ka zk ki ij pat.out₁ pat.mid₁ tw' read
  intro G₀ G₁ g₀ g₁
  obtain ⟨U₀,test₀⟩ := slots₀.enumerate H num left.graphs.1 g₀
  obtain ⟨U₁,test₁⟩ := slots₁.enumerate H num right'.graphs.1 g₁
  refine ⟨U₀,U₁,test₀,test₁,?_⟩
  obtain ⟨l,D₀,D₁,D₂,tri,outer,omit₀,omit₁⟩ :=
    supply.beforeFreeze H trees zz tr zk ki ij ia height num bank chart mask pair' ad
      tests miss g₀ g₁
  have first : JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ U₀ D₀ D₂ :=
    test₀.service H trees num bank left.graphs zk ka omit₀
  have second : JointService w a L W I z o N k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ U₁ D₁ D₂ :=
    test₁.service H trees num bank right'.graphs zk ka omit₁
  have reached := tri.fuseBoth H trees num bank chart pair'.splice.product ad
    left.toFullTypedChart right'.toFullTypedChart first second outer
  have conflict := data.reindexTriangle H trees.nats trees.height lad tw gt rt gf D₀ D₁ D₂
  exact ⟨l,D₀,D₁,D₂,tri,tri.movesOnBoth H trees num bank chart mask pair' ki ij ia pat left right',
    first,second,reached,fun yes => conflict.incompatible left.graphs right'.graphs
      yes.1 yes.2 miss reached⟩

end IU4102.Native
