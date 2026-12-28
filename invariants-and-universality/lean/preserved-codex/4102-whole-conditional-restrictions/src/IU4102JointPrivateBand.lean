import IU4102JointDoubleGap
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

def OldUpper (i j b S U Y Z : V) : Prop :=
  ∀ n r, row S i n → rel U i n r → ∀ q, q ∈ b → (LinkBit Y j q r ↔ LinkBit Z j q r)

def PrivateSlots (k c b Y Z : V) : Prop :=
  ∀ t, t ∈ b → ¬ Incident c t →
    ∀ x y, rel Y k t x → rel Z k t y → SlotRead k b x y

theorem PrivateRead.toBand (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂)) (ki : succ k i) (ia : i ∈ a) (bw : b ∈ w) (marks : MarkBank w a L W S)
    (mv : DiagramMove w a L W U D₂ Y) (fit : PrivateRead k i c₀ b S U Y Z)
    (ij : succ i j) (raw : RawAddressData w a Z) (upper : OldUpper i j b S U Y Z) :
    ∃ T R Y₃, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      DiagramMove w a L W R D₂ Y₃ ∧ PrivateSlots k c₀ b Y₃ Z ∧
      MarksThrough T R k b ∧ (j ∈ a → MarksThrough T R j b) ∧
      BandFit k i j c₀ b T R D₂ Z := by
  obtain ⟨A,bank,inc,oi,ok,ja⟩ := marks.topMarks H trees zz tr ki ij ia mv.per bw
  have prep : PrivateRead k i c₀ b A U Y Z := by
    intro m t am mt tb priv
    have yes := fit m t (ok m am) mt tb priv
    exact ⟨yes.1,fun n r an => yes.2 n r (oi n an)⟩
  obtain ⟨T,R,Y₂,gr,banks,run,hit,lower,oi',_⟩ :=
    prep.fill H trees zz tr mid joint away trial ki ia bw bank mv raw
  have first : Grows w a L W S U A U := ⟨bank,mv.per,inc,fun _ _ _ _ g => g⟩
  refine ⟨T,R,Y₂,first.chain gr,banks,run,?_,lower,fun h => gr.markedThrough (ja h),?_⟩
  · intro t tb priv
    obtain ⟨m,sm,mt⟩ := lower t tb
    exact (hit _ _ sm mt tb priv).1
  intro n r sn nr m t tb
  have an := oi' _ sn
  constructor
  · intro mt priv
    obtain ⟨x,sx,xt⟩ := lower t tb
    cases run.per.distinct mt xt
    exact (run.link H ki nr mt).trans ((hit m t sx mt tb priv).2 n r sn nr)
  intro mt
  exact (mv.link H ij (gr.preimage (ja (run.per.types mt).1 _ tb) mt)
    (gr.pull mv.per an nr)).trans (upper n r (oi n an) (gr.pull mv.per an nr) _ tb)

theorem PrivateSlots.preserve (H : ZF V) (trees : AddressTrees w a L W)
    (mv : DiagramMove w a L W U D₂ Y)
    (hit : PrivateSlots k c₀ b Y Z)
    (run : DiagramMove w a L W R D₂ Y₃)
    (gr : Grows w a L W S U T R) (same : BankBelow U R k)
    (low : MarksThrough S U k b) :
    PrivateSlots k c₀ b Y₃ Z := by
  intro t tb private' x y tx ty
  obtain ⟨m,sm,mt⟩ := low t tb
  obtain ⟨ka,mw,tw⟩ := mv.per.types mt
  obtain ⟨x',mx⟩ := mv.source.cellAt ka mw
  obtain ⟨z,tz⟩ := mv.target.cellAt ka tw
  cases mv.coincide H trees run same mt (gr.2.2.2 _ _ _ sm mt) mx mx tz tx
  exact hit _ tb private' _ _ tz ty

end IU4102.Native
