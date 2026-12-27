import IU4102MatchBand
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

set_option maxHeartbeats 800000 in
theorem BandFit.addMember (H : ZF V) (trees : AddressTrees w a L W) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U)
    (raw : RawAddressData w a D₂) (bw : b ∈ w) (marks : MarkBank w a L W S)
    (up : j ∈ a → MarksThrough S U j b) (fit : BandFit k i j c₀ b S U D₂ Z)
    (tw : t ∈ w) (free : ¬ MarkedTarget S U i t) :
    ∃ T R, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      BandFit k i j c₀ b T R D₂ Z ∧ MarkedTarget T R i t := by
  have hw := trees.nats
  obtain ⟨Y,ry,read⟩ := joint.right.diagram H trees raw
  have old : DiagramMove w a L W U D₂ Y := ⟨joint.right,raw,ry,(read Y).mpr rfl⟩
  obtain ⟨h,gh,down⟩ := matchingDown H hw Z i t
  obtain ⟨g,gg,above⟩ := matchingUp H hw Z j t
  obtain ⟨R,m,l,n,rev,hold,mt,_,_,_,_,_,realize⟩ :=
    test.change H trees ki ij ia mid.classes old marks joint.common₁ tw free bw bw gh gg
  obtain ⟨Y',mv⟩ := rev.run H trees raw
  obtain ⟨lo,_,hi⟩ := realize _ mv
  obtain ⟨T,grows,target,add⟩ := rev.attachClosed H trees marks mt
  refine ⟨T,R,grows,joint.reviseRight trees ki ia mid rev hold,?_,target⟩
  intro m' t' sm' mt' n' r rb
  rcases add m' sm' with sm|eq
  · have yes := fit _ _ sm (grows.pull joint.right sm mt') n' r rb
    exact ⟨fun nr => yes.1 ((rev.before k (succMem ki) n' r).mpr nr),
      fun nr => yes.2 (grows.preimage (up (rev.per.types nr).1 _ rb) nr)⟩
  subst m'
  cases rev.per.single mt mt'
  constructor
  · intro nr priv
    obtain ⟨v,rv⟩ := total gh (rev.per.types nr).2.2
    exact (mv.link H ki mt nr).trans ((lo _ _ rb rv priv).trans (down _ _ rv).symm)
  intro nr
  have ja := (rev.per.types nr).1
  exact (mv.link H ij nr mt).trans
    ((hi ja).matching H hw bw gg above r rb (up ja r rb))

end IU4102.Native
