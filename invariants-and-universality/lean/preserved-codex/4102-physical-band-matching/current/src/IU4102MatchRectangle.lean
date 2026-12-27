import IU4102MatchAddMember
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

set_option maxHeartbeats 950000 in
theorem BandFit.fill (H : ZF V) (trees : AddressTrees w a L W) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U)
    (raw : RawAddressData w a D₂) (bw : b ∈ w) (marks : MarkBank w a L W S)
    (up : j ∈ a → MarksThrough S U j b) (fit : BandFit k i j c₀ b S U D₂ Z) (dw : d ∈ w) :
    ∃ T R, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      BandFit k i j c₀ b T R D₂ Z ∧ MarksThrough T R i d := by
  obtain ⟨Q,_,lookup⟩ := jointSpace H w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀
  have solved := fillTargets H trees.nats marks joint.right i dw
    (fun T R => val Q U₀ R ∧ (j ∈ a → MarksThrough T R j b) ∧ BandFit k i j c₀ b T R D₂ Z)
    (both (valF 10 11 0) (both (.imp (.mem 12 4) (reachesBoundF 1 0 12 13))
      (bandFitF 14 9 12 15 13 1 0 16 17)))
    (push Q (push U₀ (push j (push b (push k (push c₀ (push D₂ fun _ => Z)))))))
    (by intros; simp only [andS,valS,sat,reachesBoundS,bandFitS,push])
    ⟨(lookup _ _).mpr joint,up,fit⟩ (by
      rintro T R t tm _ ⟨qr,upper,fits⟩ tw free
      obtain ⟨T',R',gr,joint',ok,hit⟩ := fits.addMember H trees ki ij ia mid test
        ((lookup _ _).mp qr) raw bw tm upper tw free
      exact ⟨T',R',gr,⟨(lookup _ _).mpr joint',fun ja => gr.markedThrough (upper ja),ok⟩,hit⟩)
  obtain ⟨T,R,gr,⟨qr,_,ok⟩,hit⟩ := solved
  exact ⟨T,R,gr,(lookup _ _).mp qr,ok,hit⟩

def BandRead (i j c b d Y Z : V) : Prop :=
  ∀ t r, t ∈ d → r ∈ b →
    (¬ Incident c r → (LinkBit Y i t r ↔ LinkBit Z i t r)) ∧
    (LinkBit Y j r t ↔ LinkBit Z j r t)

theorem BandFit.actual (H : ZF V) (trees : AddressTrees w a L W) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (bw : b ∈ w) (raw : RawAddressData w a Z)
    (mv : DiagramMove w a L W U D Y)
    (fit : BandFit k i j c b S U D Z) (all' : MarksThrough S U i d) :
    BandRead i j c b d Y Z := by
  intro t r td rb
  obtain ⟨m,sm,mt⟩ := all' t td
  have rw := (omegaOrd H trees.nats).1 b bw r rb
  constructor
  · obtain ⟨n,nr⟩ := mv.per.ontoAt (trees.height.1 _ ia _ (succMem ki)) rw
    exact fun aside => (mv.link H ki mt nr).symm.trans ((fit m t sm mt n r rb).1 nr aside)
  by_cases ja : j ∈ a
  · obtain ⟨n,nr⟩ := mv.per.ontoAt ja rw
    exact (mv.link H ij nr mt).symm.trans ((fit m t sm mt n r rb).2 nr)
  exact iff_of_false (missingLink mv.target ja _ _) (missingLink raw ja _ _)

end IU4102.Native
