import IU13BRankClockSigned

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

def Result (M : ZFCModel.{0}) (κ F d k r s T D η L R p H U V Q I A : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    M.sub u e → M.sub v e → ∀ h, M.Map h T (M.power D) →
    (∀ z, M.mem z T → M.atPair η z (M.app h z)) →
    (winII M M.omega I A x e u v ↔ Accepted M κ F d k r s D L R p H U V h x e u v) ∧
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔ Accepted M κ F d k r s D L R p H U V h x e u v) ∧
    (¬ M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      Stops M e ∨ Accepted M κ F d k s r D L R p H U V h x e u v)

variable {P₀ : M.obj}

theorem result (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (rt : Root M p) (rd : Readouts M D H U V)
    (ar : Arcs M D L R κ H) (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (cl : complement M (M.power M.omega) W I)
    (l : M.sub M.omegaOne κ) (a : Outcomes M F d k r s Q)
    (t : M.Product (M.power M.omega) (M.power M.omega) P₀)
    (q : coded_payoff M P₀ I A Q) :
    Result M κ F d k r s T D η L R p H U V Q I A := by
  intro x e u v hx he hu hv su sv h mh ev
  have e₀ := signs w m inj wf cl l a hx he hu hv
  have pos := signed (x := x) (d := d) (k := k) (r := r) (s := s)
    h' c u₀ wk rt rd ar he hu hv su sv mh ev ⟨d,m,inj⟩
  have neg := signed (x := x) (d := d) (k := k) (r := s) (s := r)
    h' c u₀ wk rt rd ar he hu hv su sv mh ev ⟨d,m,inj⟩
  have payoff := payoff_value t q hx he hu hv
  simp only [su,sv, true_and, not_true_eq_false, false_or, pos, neg] at e₀ payoff
  exact ⟨payoff.symm.trans e₀.1,e₀⟩

end IU13B1.RankClock
