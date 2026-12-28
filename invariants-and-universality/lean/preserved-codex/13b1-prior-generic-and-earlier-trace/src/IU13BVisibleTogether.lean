import IU13BVisiblePath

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


structure Runner (M : ZFCModel.{0}) (F d W κ μ T P D η L R p H U V g G π : M.obj) : Prop where
  words : Wadge.words M F
  md : M.Map d F M.omega
  inj : M.InjOn d F
  onto : M.Onto d F M.omega
  wf : WF M F d W
  sub : M.sub M.omegaOne κ
  c : M.Card κ
  wk : M.mem M.omega κ
  ul : Ultra M κ μ
  norm : Normal M κ μ
  bundle : Bundle M κ μ T P D η
  rt : Root M p
  rd : Readouts M D H U V
  ar : Arcs M D L R κ H
  grid : Grid M π
  run : ∀ y, real M y → Run M M.omega d π y (M.app g y)
  aligned : Aligned M T g G π

theorem Runner.together (a : Runner M F d W κ μ T P D η L R p H U V g G π)
    (he : real M e) (su : M.sub u e) (sv : M.sub v e) (fr : frequent M e)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z))
    (h₁ : M.mem y₁ W) (h₂ : M.mem y₂ W) (x : M.obj) :
    ∃ b, Visit M D L R p H U V h x e u v b ∧ Enacted M F d π κ μ T G b e u v y₁ ∧
      Enacted M F d π κ μ T G b e u v y₂ := by
  have r₁ := ((a.wf _).mp h₁).1
  have r₂ := ((a.wf _).mp h₂).1
  obtain ⟨f₁,l₁⟩ := label a.words a.md a.inj a.onto a.wf h₁ a.sub
  obtain ⟨f₂,l₂⟩ := label a.words a.md a.inj a.onto a.wf h₂ a.sub
  obtain ⟨b,v₀,p₁,p₂⟩ := paired a.bundle a.c a.ul a.wk a.rt a.rd a.ar he su sv fr mh events
    ⟨d,a.md,a.inj⟩ l₁.falls l₂.falls ((a.run _ r₁).diagram a.grid a.md a.inj l₁)
      ((a.run _ r₂).diagram a.grid a.md a.inj l₂) x
  exact ⟨b,v₀,enact a.md a.inj a.c.1 a.ul a.norm a.wk a.bundle.boards a.aligned r₁ su sv p₁,
    enact a.md a.inj a.c.1 a.ul a.norm a.wk a.bundle.boards a.aligned r₂ su sv p₂⟩

def Projected (M : ZFCModel.{0}) (κ μ T G π F d k r s D L R p H U V h x e u v : M.obj) :=
  ∃ b, Visit M D L R p H U V h x e u v b ∧
    SignedPlay M F d k r s x e u v (Enacted M F d π κ μ T G b e u v)

end IU13B1.VisibleOrder
