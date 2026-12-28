import IU4102JointMatrixFusion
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

def MatrixTriangle (w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f : V) : Prop :=
  ∀ G₀ G₁, fam G₀ (el w) → fam G₁ (el w) →
    ∃ U₀ U₁, OmissionTest w k V₀ G₀ U₀ ∧ OmissionTest w k V₂ G₁ U₁ ∧
    ∃ D₀ D₁ D₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      BothMatrices w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      ∀ T₀ T₁, MatrixTests w k i j c₀ V₁ T₀ → MatrixTests w k i j c₁ V₃ T₁ →
        ∃ A G, RealTests w A ∧ RealTests w G ∧
          (∀ x, Passes w A x ↔ Passes w U₀ x ∧ Passes w T₀ x) ∧
          (∀ x, Passes w G x ↔ Passes w U₁ x ∧ Passes w T₁ x) ∧
          ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ A G D D₀ D₁ D₂ ∧
          ¬ (HitsThroughout w t f V₀ V₁ A ∧ HitsThroughout w t f V₂ V₃ G)

set_option maxHeartbeats 2200000 in
theorem PassingSupply.matrixTriangle (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (gf : fam f (cls (el X) (meet R a)))
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) : MatrixTriangle w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  have prod := pair'.splice.product
  have slots₀ : SlotOpenness w k V₀ := fun _ _ _ tw' read =>
    left.slot H trees.nats num bank chart ka zk ki ij pat.out₀ pat.mid₀ tw' read
  have slots₁ : SlotOpenness w k V₂ := fun _ _ _ tw' read =>
    right'.slot H trees.nats num bank chart ka zk ki ij pat.out₁ pat.mid₁ tw' read
  intro G₀ G₁ g₀ g₁
  obtain ⟨U₀,base₀⟩ := slots₀.enumerate H num left.graphs.1 g₀
  obtain ⟨U₁,base₁⟩ := slots₁.enumerate H num right'.graphs.1 g₁
  obtain ⟨D',ga,read⟩ := pair'.strengthenLists H trees.nats trees.height num bank chart mask
    ka zk tests g₀ g₁
  have miss' : MissesThroughout w t f p₄ p₅ D' := by
    intro r gr pass
    obtain ⟨Y,ry⟩ := total pair'.graphs.1 gr
    obtain ⟨Z,rz⟩ := total pair'.graphs.2 gr
    exact miss r gr (((read _ _ _ ry rz).mp pass).1)
  obtain ⟨D₀,D₁,D₂,tri,reserve,outer,_⟩ :=
    supply.retainReserve H trees zz tr zk ki ij ia num bank chart mask pair' ad pat ga miss'
      tests tests
  obtain ⟨endpoints,omit₀,omit₁⟩ := outer.retain H trees ka zk read
  have fst : JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ U₀ D₀ D₂ :=
    base₀.service H trees num bank left.graphs zk ka omit₀
  have snd : JointService w a L W I z o N k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ U₁ D₁ D₂ :=
    base₁.service H trees num bank right'.graphs zk ka omit₁
  have mid := (chart.space _).mp tri.seed.in₂
  have a₀ := fst.fuse H trees num bank chart prod ad ((chart.space _).mp tri.seed.in₀)
    mid tri.firstMiddle left.toFullTypedChart
  have a₁ := snd.fuse H trees num bank chart prod ad ((chart.space _).mp tri.seed.in₁)
    mid tri.secondMiddle right'.toFullTypedChart
  have both' := tri.matrices H trees zz tr num bank chart prod ad ki ij ia pat left right' reserve
  refine ⟨U₀,U₁,base₀,base₁,D₀,D₁,D₂,tri,both',endpoints,?_⟩
  intro T₀ T₁ first second
  obtain ⟨_,_,hit₀,hit₁⟩ := both' _ _ first second
  obtain ⟨A',ga',pa⟩ := intersectTests H trees.nats base₀.1 first.1
  obtain ⟨G',gg,pg⟩ := intersectTests H trees.nats base₁.1 second.1
  have reached : ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ A' G' D D₀ D₁ D₂ :=
    ⟨base₀.join H trees zk ka a₀ hit₀ pa,base₁.join H trees zk ka a₁ hit₁ pg,endpoints⟩
  have no := data.reindexTriangle H trees.nats trees.height lad tw gt rt gf D₀ D₁ D₂
  exact ⟨A',G',ga',gg,pa,pg,reached,fun yes =>
    no.incompatible left.graphs right'.graphs yes.1 yes.2 miss reached⟩

end IU4102.Native
