import IU4102JointJointProjection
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

theorem StreamProduct.spreadTests (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (closed : ClosedCodes w P)
    (cover : ∀ x, maps x w w → ∃ s, s ∈ P ∧ val u s x)
    (left : Spread w u P) (right' : Spread w v P)
    (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ x, maps x w w → Passes w A x →
      ∃ s y, s ∈ P ∧ val u s x ∧ val v s y ∧ Passes w D y := by
  obtain ⟨z,gz,_⟩ := passRealTests H hw ad tests
  obtain ⟨s,sp,_⟩ := cover z gz
  have live : ∃ s, s ∈ P := ⟨s,sp⟩
  obtain ⟨g,glob,run,exact'⟩ := greedyMap H hw P
  obtain ⟨f,first,rf⟩ := left.project H hw closed live prod.openProjection glob run
  obtain ⟨h,last,rh⟩ := right'.project H hw closed live prod.swap.openProjection glob run
  obtain ⟨T,gt,check⟩ := doubleTests H hw tests last last
  have full : onto f (RealStream w) := by
    intro x gx
    obtain ⟨r,rp,rx⟩ := cover _ gx
    exact ⟨r,(rf _ _).mpr ⟨r,exact' r (closed.1 r rp) rp,rx⟩⟩
  obtain ⟨A,ga,get⟩ := first.imageTests H hw ad full gt
  refine ⟨A,ga,?_⟩
  intro x gx px
  obtain ⟨r,rx,pr⟩ := get x gx px
  obtain ⟨q,rq,qx⟩ := (rf _ _).mp rx
  have gq := (typed glob rq).2
  obtain ⟨y,qy⟩ := total prod.snd gq
  have ry := (rh _ _).mpr ⟨q,rq,qy⟩
  exact ⟨q,y,closed.2 q gq (((run _ _).mp rq).2.approx H hw closed.1 live),
    qx,qy,(check r y y ry ry pr).1⟩

end IU4102.Native
