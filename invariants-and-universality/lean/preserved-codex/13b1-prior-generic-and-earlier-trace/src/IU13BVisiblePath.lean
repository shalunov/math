import IU13BVisiblePersist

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
open IU13B1.RankClock
variable {P₀ ρ₀ ρ₁ ρ₂ G : M.obj}


def Enacted (M : ZFCModel.{0}) (F d π κ μ T G b e u v y : M.obj) :=
  Rule M T G F d π κ μ y e u v ∧
  ∃ f, Falling M F d y κ f ∧
    (∀ n z A, M.mem n M.omega → M.mem z T → View M n n y e u v z →
      Slice M F d n A → Diagram M d π (M.app G z) A f) ∧
    ∀ i, M.mem i F → ∃ n, M.mem n M.omega ∧ ∀ j, M.mem j M.omega → M.mem n j →
      Shown M b j (M.app f i)

theorem enact (md : M.Map d F M.omega) (inj : M.InjOn d F)
    (o : M.Ordinal κ) (ul : Ultra M κ μ) (norm : Normal M κ μ) (wk : M.mem M.omega κ)
    (h : ∀ z, M.mem z T ↔ Shape M M.omega z False)
    (k : Aligned M T g G π) (hx : real M x) (su : M.sub u e) (sv : M.sub v e)
    (p : Posted M F d π κ b (M.app g x) x) :
    Enacted M F d π κ μ T G b e u v x := by
  obtain ⟨f,a,r,s⟩ := p
  refine ⟨rule_of_diagram md inj o ul norm wk h k hx su sv a r,f,a,?_,s⟩
  intro n z A hn hz view q i j hi hj
  exact (r _ _ ((q _).mp hi).1 ((q _).mp hj).1).trans
    (k _ _ _ _ _ _ _ hx hn hz view _ _ (front q md hi) (front q md hj))

theorem paired (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (rt : Root M p)
    (rd : Readouts M D H U V) (ar : Arcs M D L R κ H) (he : real M e)
    (su : M.sub u e) (sv : M.sub v e) (fr : frequent M e)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z))
    (small : Count M F) (w₁ : Falling M F d y₁ κ f₁) (w₂ : Falling M F d y₂ κ f₂)
    (z₁ : Diagram M d π ρ₁ F f₁) (z₂ : Diagram M d π ρ₂ F f₂) (x : M.obj) :
    ∃ b, Visit M D L R p H U V h x e u v b ∧ Posted M F d π κ b ρ₁ y₁ ∧ Posted M F d π κ b ρ₂ y₂ := by
  obtain ⟨g,mg,inj,l₁,l₂⟩ := RankClock.schedule c.1 wk small w₁.1 w₂.1
  obtain ⟨X,hx,good⟩ := h'.common u₀ wk su sv x mh events
  obtain ⟨f,mf,drop⟩ := clock he fr
  obtain ⟨a,b,l,w,rl,mw,jw,st,ra,al,k'⟩ := pack h' c u₀ wk su sv mh hx good mf mg inj
  obtain ⟨l',r'⟩ := follows c u₀ wk hx rt rd ar su sv mf drop ra al k'
  refine ⟨b,⟨l',r',remains st,?_⟩,post c.1 (u₀.sets _ hx) rl mg mw jw st l₁ w₁ z₁,
    post c.1 (u₀.sets _ hx) rl mg mw jw st l₂ w₂ z₂⟩
  intro i hi z hz
  obtain ⟨z',_,hz',_,_,d'⟩ := al.2 _ hi
  exact same_view hz' hz ▸ d'

end IU13B1.VisibleOrder
