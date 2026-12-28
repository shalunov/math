import IU13BRankClockPersist

namespace IU13B1.RankClock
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

def Visit (M : ZFCModel.{0}) (D L R p H U V h x e u v b : M.obj) :=
  Path M D L R p x b ∧ Tracks M H U V b e u v ∧ Remains M b ∧
    ∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z → M.mem (M.app b i) (M.app h z)

theorem witness (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (rt : Root M p)
    (rd : Readouts M D H U V) (ar : Arcs M D L R κ H) (he : real M e)
    (su : M.sub u e) (sv : M.sub v e) (fr : frequent M e)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z))
    (small : Count M F) (w₁ : Falling M F d y₁ κ f₁) (w₂ : Falling M F d y₂ κ f₂) (x : M.obj) :
    ∃ b, Visit M D L R p H U V h x e u v b ∧ Carried M F d κ b y₁ ∧ Carried M F d κ b y₂ := by
  obtain ⟨g,mg,inj,l₁,l₂⟩ := schedule c.1 wk small w₁.1 w₂.1
  obtain ⟨X,hx,good⟩ := h'.common u₀ wk su sv x mh events
  obtain ⟨f,mf,drop⟩ := clock he fr
  obtain ⟨a,b,l,w,rl,mw,jw,st,ra,al,k'⟩ := pack h' c u₀ wk su sv mh hx good mf mg inj
  obtain ⟨l',r'⟩ := follows c u₀ wk hx rt rd ar su sv mf drop ra al k'
  refine ⟨b,⟨l',r',remains st,?_⟩,carry (u₀.sets _ hx) rl mg mw jw st l₁ w₁,
    carry (u₀.sets _ hx) rl mg mw jw st l₂ w₂⟩
  intro i hi z hz
  obtain ⟨z',_,hz',_,_,d'⟩ := al.2 _ hi
  exact same_view hz' hz ▸ d'

end IU13B1.RankClock
