import IU13BCausalRealized

namespace IU13B1.VisibleOrder
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}

def Before (M : ZFCModel.{0}) (o s t : M.obj) :=
  ∃ i, M.mem i o ∧ (∀ j, M.mem j i → ∃ a, M.atPair s j a ∧ M.atPair t j a) ∧
    ∃ a, M.atPair s i a ∧ ∀ b, M.atPair t i b → M.mem a b

def Apart (M : ZFCModel.{0}) (s t i : M.obj) :=
  (∃ a, M.atPair s i a ∧ ¬M.atPair t i a) ∨ (∃ a, M.atPair t i a ∧ ¬M.atPair s i a)

theorem pair_eq (l : M.Map s n M.omega) (a₀ : M.atPair s i a) (b₀ : M.atPair s i b) :
    a = b := (map_at l a₀).symm.trans (map_at l b₀)

theorem not_before (M : ZFCModel.{0}) (s : M.obj) : ¬Before M M.omega s s := by
  rintro ⟨_,_,_,_,k,q⟩
  exact not_self M _ (q _ k)

theorem before_trans (mt : M.Map t m M.omega) (mu : M.Map u n M.omega)
    (l : Before M M.omega s t) (r : Before M M.omega t u) : Before M M.omega s u := by
  obtain ⟨i,hi,a₀,p,b₀,g⟩ := l
  obtain ⟨j,hj,c₀,q,d₀,h⟩ := r
  have common (k) (e : M.mem k i) (w : M.mem k j) :
      ∃ a, M.atPair s k a ∧ M.atPair u k a := by
    obtain ⟨a,a₁,a₂⟩ := a₀ _ e
    obtain ⟨b,b₁,b₂⟩ := c₀ _ w
    obtain rfl := pair_eq mt a₂ b₁
    exact ⟨_,a₁,b₂⟩
  rcases M.omega_ord.2.2 i j hi hj with rfl|l|l
  · refine ⟨i,hi,fun k w => common _ w w,p,b₀,?_⟩
    intro z u'
    exact M.omega_ord.2.1 _ (pair_domain mu u').2 _ (h _ u') _ (g _ d₀)
  · obtain ⟨_,k,z⟩ := c₀ _ l
    refine ⟨i,hi,fun k e => common k e (M.omega_ord.2.1 _ hj _ l _ e),p,b₀,?_⟩
    intro b w
    exact (pair_eq mu z w) ▸ g _ k
  obtain ⟨y,h₁,h₂⟩ := a₀ _ l
  obtain rfl := pair_eq mt h₂ d₀
  exact ⟨j,hj,fun k e => common k (M.omega_ord.2.1 _ hi _ l _ e) e,_,h₁,h⟩

end IU13B1.VisibleOrder
