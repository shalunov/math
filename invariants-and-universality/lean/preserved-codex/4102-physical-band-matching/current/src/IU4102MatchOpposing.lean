import IU4102MatchEndpoint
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


/-- Prescribe a nonshared column in a fresh member of the actual middle
    class. The opposite projection still has its own labelled partner. -/
theorem MiddleExtension.opposite (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁)
    (first : DiagramMove w a L W U₀ D₀ Y₀) (old : DiagramMove w a L W U₁ D₂ Y₂)
    (marks : MarkBank w a L W S) (tw : t ∈ w) (free : ¬ MarkedTarget S U₁ i t)
    (bw : b ∈ w) (rw : r ∈ w) (aside : ¬ Incident c₀ r) (P : Prop) :
    ∃ U₂ Y₃ m l n, Revision w a L W i S U₁ U₂ ∧ HoldsClass i p₀ U₁ U₂ ∧
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₂ ∧ DiagramMove w a L W U₂ D₂ Y₃ ∧
      TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₃ ∧ rel U₂ i m t ∧
      m ∉ b ∧ l ∉ b ∧ n ∉ b ∧ val p₁ m l ∧ MemberPair p₃ p₁ q₃ q₁ n m ∧
      (∀ x, x ∈ w → Incident c₀ x → (LinkBit Y₃ i t x ↔ LinkBit Y₂ i t x)) ∧
      ¬ (LinkBit Y₃ i t r ↔ P) := by
  classical
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨d,dw,rd⟩ := hw.1.2 r rw
  obtain ⟨h,gh,read⟩ := matchingCode H hw (fun _ => ¬ P)
    (if P then (.bot : F) else .imp .bot .bot) (fun _ => w)
    (by intros; by_cases p : P <;> simp [p,sat])
  obtain ⟨U₂,m,l,n,rev,keep,mt,mb,lb,nb,ml,pair',go⟩ := test.change H trees ki ij ia mid.classes
    old marks joint.common₁ tw free bw dw gh gh
  obtain ⟨Y₃,move⟩ := rev.run H trees old.source
  have new' := joint.reviseRight trees ki ia mid rev keep
  have ok := new'.transport H trees ka ki ij wing mid first move seed
  obtain ⟨down,retained,_⟩ := go Y₃ move
  obtain ⟨v,rv⟩ := total gh rw
  have opposite := (down _ _ (succMem rd) rv aside).trans (read r v rv).symm
  refine ⟨U₂,Y₃,m,l,n,rev,keep,new',move,ok,mt,mb,lb,nb,ml,pair',retained,?_⟩
  intro eq
  have no := fun p : P => opposite.mp (eq.mpr p) p
  exact no (eq.mp (opposite.mpr no))


end IU4102.Native
