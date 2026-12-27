import IU4102MatchBoard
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

/-- Reopen the actual typed chart after matching both faces of a block. -/
theorem BandFit.reposition (H : ZF V) (trees : AddressTrees w a L W)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U)
    (win : PairWindow w a L W I z o N k V₀ V₁ D₀ D₂ S₀ S₁ U₀ U Y₀ Y₂ s d)
    (marks : MarkBank w a L W S) (inc : IncludesMarks S₁ S) (bw : b ∈ w)
    (up : j ∈ a → MarksThrough S U j b) (fit : BandFit k i j c₀ b S U D₂ Z)
    (raw : RawAddressData w a Z) (hw : h ∈ w) :
    ∃ T R Y' q, Grows w a L W S₁ U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      val V₀ q Y₀ ∧ val V₁ q Y' ∧ SameWord s q d ∧ DiagramMove w a L W R D₂ Y' ∧
      BandRead i j c₀ b h Y' Z := by
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨T,R,gr,banks,filled,all'⟩ := fit.fill H trees ki ij ia mid test joint
    win.move₁.source bw marks up hw
  obtain ⟨Y',ry,read⟩ := banks.right.diagram H trees win.move₁.source
  have mv : DiagramMove w a L W R D₂ Y' :=
    ⟨banks.right,win.move₁.source,ry,(read Y').mpr rfl⟩
  have same := banks.transport H trees ka ki ij wing mid win.move₀ mv seed
  have step : Grows w a L W S₁ U T R :=
    ⟨gr.1,gr.2.1,inc.chain gr.2.2.1,fun _ _ _ sm mt => gr.2.2.2 _ _ _ (inc _ _ sm) mt⟩
  have near := win.win₁.near H win.move₁ mv step.2.2.2
  have refl : Near w I z o N d Y₀ Y₀ := by
    intro _ _ _ _ _ _ _ _ l r
    cases win.move₀.target.cellUnique l r
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨q,_,word,qy,qz⟩ := full.reopen _ _ _ _ _ _ win.code₀ win.code₁
    (typed full.graphs.1 win.code₀).2 ((chart.space _).mpr ry) same win.length refl near
  exact ⟨T,R,Y',q,step,banks,qy,qz,word,mv,filled.actual H trees ki ij ia bw raw mv all'⟩

/-- Each open component may use its own finite set of lower and upper
neighbours. Within those columns the member index is unbounded. -/
def BandTests (w i j c V₁ D : V) : Prop :=
  RealTests w D ∧ ∀ n, n ∈ w → ∃ b, b ∈ w ∧ ∀ s Z, val V₁ s Z → row D n s →
    ∃ h, h ∈ w ∧ ∀ q Y, val V₁ q Y → BandRead i j c b h Y Z → row D n q

end IU4102.Native
