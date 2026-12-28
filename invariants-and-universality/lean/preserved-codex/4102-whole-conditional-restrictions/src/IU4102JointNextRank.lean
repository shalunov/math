import IU4102JointSpacing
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

theorem AddressTrees.gap (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (ia : i ∈ a)
    (p : PhysicalParent w a L W i x r m) : r ∈ k := by
  obtain ⟨ri,_,n,b,l,_,_,_,_,ln,lb⟩ := trees.parentType p
  rcases (ki r).mp ri with rk|rfl
  · exact rk
  exact (noSuccessiveRungs H trees.nats trees.height zz ia ki
    (tr _ _ _ lb) (tr _ _ _ ln)).elim

theorem ExchangeAction.nextRank (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (act : ExchangeAction w a L W k m n U) (xy : rel U i x y) :
    x = y := by
  have ia := (act.act.types xy).1
  have fixed : ∀ b r, b ∈ k → r ∈ w → rel U b r r := by
    intro b r bk rw
    have ka := trees.height.1 _ ia _ (succMem ki)
    obtain ⟨s,rs⟩ := act.act.defined (trees.height.1 _ ka _ bk) rw
    cases act.before b r s bk rs
    exact rs
  have sib : Siblings w a L W i x y := by
    intro b l
    exact ⟨fun h => (act.act.parent _ _ _ _ _ _ xy
      (fixed b l (trees.gap H zz tr ki ia h) (trees.parentType h).2.1)).mp h,
      fun h => (act.act.parent _ _ _ _ _ _ xy
      (fixed b l (trees.gap H zz tr ki ia h) (trees.parentType h).2.1)).mpr h⟩
  obtain ⟨d,_,xd⟩ := trees.digit (i := i) (act.act.types xy).2.1
  exact trees.fibreUnique H sib xd (act.beyond i x y d (asymm H (succMem ki))
    (by intro eq; subst i; exact noSelfMem H k (succMem ki)) xy xd)

end IU4102.Native
