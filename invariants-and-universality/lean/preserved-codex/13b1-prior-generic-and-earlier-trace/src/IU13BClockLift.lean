import IU13BClockPath

namespace IU13B1.Clock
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


theorem realizes (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (rt : Root M p)
    (rd : Readouts M D H U V) (ar : Arcs M D L R κ H) (he : real M e)
    (su : M.sub u e) (sv : M.sub v e) (fr : frequent M e)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z))
    (x : M.obj) :
    ∃ b, Path M D L R p x b ∧ Tracks M H U V b e u v ∧
      ∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z → M.mem (M.app b i) (M.app h z) := by
  obtain ⟨X,hx,good⟩ := h'.common u₀ wk su sv x mh events
  obtain ⟨f,mf,drop⟩ := clock he fr
  obtain ⟨a,b,ra,al,k'⟩ := build h' c u₀ wk su sv mh hx good mf
  obtain ⟨l,r'⟩ := follows c u₀ wk hx rt rd ar su sv mf drop ra al k'
  refine ⟨b,l,r',?_⟩
  intro i hi z hz
  obtain ⟨z',_,hz',_,_,d'⟩ := al.2 _ hi
  exact same_view hz' hz ▸ d'

theorem lifts (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (rt : Root M p)
    (rd : Readouts M D H U V) (ar : Arcs M D L R κ H) (I A : M.obj) :
    Safety.Lifts M D L R p H U V I A η := by
  rintro x e u v _ he _ _ su sv ⟨_,_,⟨f,sf,_⟩,_⟩ T' h bd mh ev
  obtain rfl := M.laws.ext T T' fun z => (h'.boards z).trans (bd z).symm
  exact realizes h' c u₀ wk rt rd ar he su sv (schedule.frequent he sf) mh ev x

end IU13B1.Clock
