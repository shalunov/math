import IU4102JointPrivateBand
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

def PrivateRectangle (k i j c b d Y Z : V) : Prop :=
  PrivateSlots k c b Y Z ∧ BandRead i j c b d Y Z

theorem PrivateRead.rectangle (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂))
    (marks : MarkBank w a L W S) (mv : DiagramMove w a L W U D₂ Y)
    (raw : RawAddressData w a Z) (bw : b ∈ w) (dw : d ∈ w)
    (fit : PrivateRead k i c₀ b S U Y Z) (upper : OldUpper i j b S U Y Z) :
    ∃ T R Y₃, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      DiagramMove w a L W R D₂ Y₃ ∧ PrivateRectangle k i j c₀ b d Y₃ Z ∧
      MarksThrough T R k b ∧ MarksThrough T R i d ∧ (j ∈ a → MarksThrough T R j b) := by
  obtain ⟨A,Q,Y₂,first,banks,run,read,lower,up,good⟩ :=
    fit.toBand H trees zz tr mid joint away trial ki ia bw marks mv ij raw upper
  obtain ⟨T,R,step,last,matched,all'⟩ :=
    good.fill H trees ki ij ia mid test banks mv.source bw first.1 up dw
  obtain ⟨Y₃,ry,read'⟩ := last.right.diagram H trees mv.source
  have final : DiagramMove w a L W R D₂ Y₃ :=
    ⟨last.right,mv.source,ry,(read' Y₃).mpr rfl⟩
  have same : BankBelow Q R k :=
    fun l lk n t => (banks.prefixBank _ lk n t).symm.trans (last.prefixBank _ lk n t)
  exact ⟨T,R,Y₃,first.chain step,last,final,
    ⟨read.preserve H trees run final step same lower,matched.actual H trees ki ij ia bw raw final all'⟩,
    step.markedThrough lower,all',fun ja => step.markedThrough (up ja)⟩

end IU4102.Native
