import IU4102LockSections
import IU4102NativeFixedStrip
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



def RelativePayloadSections (w a L W I z o N k u v D r : V) : Prop :=
  ∀ x y b M U₀ U₁ g₀ g₁ x₀ x₁, val u r x → val v r y → b ∈ w →
    (∀ j, j ∈ M ↔ BottomStrip w I z o N k b j) →
    TreeAction w a L W U₀ → TreeAction w a L W U₁ → FixesBelow U₀ k → FixesBelow U₁ k →
    LiftGraph w I z o N L W U₀ g₀ → LiftGraph w I z o N L W U₁ g₁ →
    val g₀ x x₀ → val g₁ y x₁ → PairedSection w u v M D x₀ x₁

set_option maxHeartbeats 900000 in
theorem StreamProduct.payloadSectionsAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ka : k ∈ a) (prod : StreamProduct w u v) (ad : AD w)
    (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ r, maps r w w → Passes w A r → RelativePayloadSections w a L W I z o N k u v D r := by
  have hw := trees.nats
  obtain ⟨g,op,axes⟩ := prod.transpose H hw
  obtain ⟨T,gt,use'⟩ := prod.stripRosterAtAnyRank H trees num bank ad op tests
  obtain ⟨A,ga,section'⟩ := prod.sections H hw ad gt
  refine ⟨A,ga,?_⟩
  intro r gr pass x y b M U₀ U₁ g₀ g₁ x₀ x₁ rx ry bw mask per₀ per₁ fix₀ fix₁ lift₀ lift₁ xx yy
  obtain ⟨T',gt',get⟩ := section' r gr pass
  obtain ⟨h₀,left,send₀⟩ := per₀.stripHistory H trees ka bw
  obtain ⟨h₁,right',send₁⟩ := per₁.stripHistory H trees ka bw
  refine ⟨T',gt',?_⟩
  intro s l m sl sm ps
  obtain ⟨q,qr,qs⟩ := prod.pair r s gr (typed prod.fst sl).1
  obtain ⟨d,gd,ld⟩ := fixedHead H (typed lift₀.fn xx).2 M (typed prod.fst sl).2
  obtain ⟨e,ge,me⟩ := fixedHead H (typed lift₁.fn yy).2 M (typed prod.snd sm).2
  obtain ⟨t,td,te⟩ := prod.pair d e gd ge
  refine ⟨t,d,e,td,te,(ld d).mpr rfl,(me e).mpr rfl,?_⟩
  intro n nw
  have hit := use' q ((get q s qr qs).mp ps) b h₀ h₁ bw left right' n nw
  obtain ⟨t',d',e',td',te',cd,ce,ok⟩ := prod.passStrip axes qr qs rx ry sl sm hit
  have eqd := (ld _).mp ((lift₀.spliceStripAtFixedLower H trees num bank fix₀ mask per₀ send₀ xx left.1).mp cd)
  have eqe := (me _).mp ((lift₁.spliceStripAtFixedLower H trees num bank fix₁ mask per₁ send₁ yy right'.1).mp ce)
  subst d'
  subst e'
  exact prod.uniquePair H hw td' te' td te ▸ ok

theorem RelativePayloadSections.atWindow (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v) (ad : AD w)
    (tests : RealTests w D) (supply : RelativePayloadSections w a L W I z o N k u v D r)
    (gr : maps r w w) (bw : b ∈ w) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (per₀ : TreeAction w a L W U₀) (per₁ : TreeAction w a L W U₁)
    (fix₀ : FixesBelow U₀ k) (fix₁ : FixesBelow U₁ k) :
    ∃ x y x₀ x₁ q, val u r x ∧ val v r y ∧
      CodeMotion w I z o N L W U₀ x x₀ ∧ CodeMotion w I z o N L W U₁ y x₁ ∧
      val u q x₀ ∧ val v q x₁ ∧ SafeSection w u v M D q := by
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  obtain ⟨g₀,l₀⟩ := liftGraph H num bank per₀ trees
  obtain ⟨g₁,l₁⟩ := liftGraph H num bank per₁ trees
  obtain ⟨x₀,xx⟩ := total l₀.fn (typed prod.fst rx).2
  obtain ⟨x₁,yy⟩ := total l₁.fn (typed prod.snd ry).2
  obtain ⟨q,q₀,q₁⟩ := prod.pair x₀ x₁ (typed l₀.fn xx).2 (typed l₁.fn yy).2
  have sec := supply x y b M U₀ U₁ g₀ g₁ x₀ x₁ rx ry bw mask per₀ per₁ fix₀ fix₁ l₀ l₁ xx yy
  exact ⟨x,y,x₀,x₁,q,rx,ry,((l₀.read _ _).mp xx).2,((l₁.read _ _).mp yy).2,q₀,q₁,
    sec.safe H trees.nats ad prod tests q₀ q₁⟩


#print axioms StreamProduct.payloadSectionsAtFixedLower
end IU4102.Native
