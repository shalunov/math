import IU4102UniformSplices
import IU4102StrongerSupply
import IU4102NativeSimultaneousSplit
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

def VectorOnTriple (w a L W X F₀ t J k U D₀ D₁ D₂ : V) : Prop :=
  (∃ Y₀ Y₁, Y₀ ∈ X ∧ Y₁ ∈ X ∧ Reindexed w a L W D₀ Y₀ ∧ Reindexed w a L W D₁ Y₁ ∧
    Passes w U Y₀ ∧ Passes w U Y₁) ∧
  ∀ n f b, val F₀ n f → val J n b →
    (Observed t f D₀ D₁ ↔ le b k) ∧
    (k ∈ b → ¬ (Observed t f D₀ D₂ ∧ Observed t f D₁ D₂))

theorem UniformSplices.onTriple (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x Z, val t x Z → rawClass X R a x Z)
    (ls : MapList X R a θ F₀) (ka : k ∈ a)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (all' : UniformSplices w a I z o N p u v t F₀ J U D)
    (outer : MeetsByIndex w a L W p₄ p₅ D D₀ D₁) (D₂ : V) :
    VectorOnTriple w a L W X F₀ t J k U D₀ D₁ D₂ := by
  obtain ⟨r,Y₀,Y₁,_,pass,ry,rz,mv,mv'⟩ := outer
  obtain ⟨py,pz,read⟩ := all'.read H mask pair' ka pass ry rz
  refine ⟨⟨Y₀,Y₁,(typed pair'.graphs.1 ry).2,(typed pair'.graphs.2 rz).2,mv,mv',py,pz⟩,?_⟩
  intro n f b nf nb
  have eq := (data.observedReindexed H trees.nats trees.height lad tw gt rt mv mv').trans
    (read n f b nf nb)
  refine ⟨eq,?_⟩
  rintro kb ⟨left,right⟩
  have bk := eq.mp (observedJoin gt (ls.2 n f nf) left right)
  exact noSelfMem H k (subOfLe (ordMember trees.height ka) bk k kb)

def VectorBase (w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D F₀ t J U : V) : Prop :=
  ∀ U₀ U₁, RealTests w U₀ → RealTests w U₁ →
    ∃ D₀ D₁ D₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ MeetsByIndex w a L W p₄ p₅ D D₀ D₁ ∧
      VectorOnTriple w a L W X F₀ t J k U D₀ D₁ D₂ ∧
      DenseOverSplit w k V₀ V₁ U₀ D₀ D₂ ∧ DenseOverSplit w k V₂ V₃ U₁ D₁ D₂ ∧
      OnSplit w k V₀ V₁ V₂ V₃ U₀ U₁ D₀ D₁ D₂ ∧
      BothMatrices w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ ∧
      ∀ T₀ T₁, MatrixTests w k i j c₀ V₁ T₀ → MatrixTests w k i j c₁ V₃ T₁ →
        ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ T₀ T₁ D D₀ D₁ D₂


set_option maxHeartbeats 1800000 in
theorem PassingSupply.vectorBaseAtSplit (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O) (lad : ladder w a L) (tw : tower w a L C E Q) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (supply : PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x Z, val t x Z → rawClass X R a x Z)
    (ls : MapList X R a θ F₀)
    (all' : UniformSplices w a I z o N p u v t F₀ J U D')
    (A' : V) (ta : RealTests w A') :
    ∃ D'', RealTests w D'' ∧
      (∀ r, Passes w D'' r ↔ Passes w D r ∧ Passes w D' r ∧ Passes w A' r) ∧
      VectorBase w a L W I z o N X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ V₀ V₁ V₂ V₃ D'' F₀ t J U := by
  obtain ⟨D'',td,read⟩ := threeTests H trees.nats tests all'.1 ta
  have strong : ∀ r, Passes w D'' r → Passes w D r := fun r pr => ((read r).mp pr).1
  have mm : MissesThroughout w t f p₄ p₅ D'' :=
    fun r gr pr => miss r gr (strong _ pr)
  have h := supply.strengthened H trees num bank chart pair' ad ki ij ia td mm strong
  have base := h.simultaneousBaseAtSplit H trees zz tr data lad tw ki ij ia num bank chart
    mask pair' ad pat left right' td mm
  refine ⟨D'',td,read,?_⟩
  intro U₀ U₁ tu tv
  obtain ⟨D₀,D₁,D₂,core,outer,both'⟩ := base U₀ U₁ tu tv
  refine ⟨D₀,D₁,D₂,core,outer,?_,both'⟩
  apply all'.onTriple H trees data lad tw gt rt ls (trees.height.1 i ia k (succMem ki)) mask pair'
  obtain ⟨r,Y₀,Y₁,gr,ok,ry,rz,my,mz⟩ := outer
  exact ⟨r,Y₀,Y₁,gr,((read _).mp ok).2.1,ry,rz,my,mz⟩

#print axioms UniformSplices.onTriple
#print axioms PassingSupply.vectorBaseAtSplit
end IU4102.Native
