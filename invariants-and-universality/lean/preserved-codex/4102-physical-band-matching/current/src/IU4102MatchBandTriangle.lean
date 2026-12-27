import IU4102MatchTwoBands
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

/-- The omitted payloads are fixed before the diagrams. The incident
tests here may be chosen after them, and may differ on the two boards. -/
def BandTriangle (w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f : V) : Prop :=
  ∀ G₀ G₁, fam G₀ (el w) → fam G₁ (el w) →
    ∃ U₀ U₁, OmissionTest w k V₀ G₀ U₀ ∧ OmissionTest w k V₂ G₁ U₁ ∧
    ∃ l D₀ D₁ D₂, TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ TwoBands w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      ∀ T₀ T₁, BandTests w i j c₀ V₁ T₀ → BandTests w i j c₁ V₃ T₁ →
        ∃ A G, RealTests w A ∧ RealTests w G ∧
          (∀ x, Passes w A x ↔ Passes w U₀ x ∧ Passes w T₀ x) ∧
          (∀ x, Passes w G x ↔ Passes w U₁ x ∧ Passes w T₁ x) ∧
          ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ A G D D₀ D₁ D₂ ∧
          ¬ (HitsThroughout w t f V₀ V₁ A ∧ HitsThroughout w t f V₂ V₃ G)

theorem RosterTriangle.join (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ad : AD w) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (gf : fam f (cls (el X) (meet R a)))
    (miss : MissesThroughout w t f p₄ p₅ D) (roster : RosterTriangle w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f) :
    BandTriangle w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D t f := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  intro G₀ G₁ g₀ g₁
  obtain ⟨U₀,U₁,base₀,base₁,l,D₀,D₁,D₂,tri,_,_,_,reached,_⟩ := roster G₀ G₁ g₀ g₁
  have bands := tri.twoBands H trees num bank chart prod ad ki ij ia pat left right'
  refine ⟨U₀,U₁,base₀,base₁,l,D₀,D₁,D₂,tri,bands,?_⟩
  intro T₀ T₁ first second
  obtain ⟨_,_,hit₀,hit₁⟩ := bands _ _ first second
  obtain ⟨A',ga,pa⟩ := intersectTests H trees.nats base₀.1 first.1
  obtain ⟨G',gg,pg⟩ := intersectTests H trees.nats base₁.1 second.1
  have all' : ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ A' G' D D₀ D₁ D₂ :=
    ⟨base₀.join H trees zk ka reached.1 hit₀ pa,base₁.join H trees zk ka reached.2.1 hit₁ pg,
      reached.2.2⟩
  have no := data.reindexTriangle H trees.nats trees.height lad tw gt rt gf D₀ D₁ D₂
  exact ⟨A',G',ga,gg,pa,pg,all',fun yes => no.incompatible left.graphs right'.graphs
    yes.1 yes.2 miss all'⟩

end IU4102.Native
