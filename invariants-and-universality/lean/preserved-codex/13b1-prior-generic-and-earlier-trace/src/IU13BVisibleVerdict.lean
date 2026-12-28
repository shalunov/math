import IU13BVisibleSigned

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


def Verdict (M : ZFCModel.{0}) (κ μ G π F d k r s T D η L R p H U V Q I A : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    M.sub u e → M.sub v e → ∀ h, M.Map h T (M.power D) →
    (∀ z, M.mem z T → M.atPair η z (M.app h z)) →
    (winII M M.omega I A x e u v ↔ Projected M κ μ T G π F d k r s D L R p H U V h x e u v) ∧
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      Projected M κ μ T G π F d k r s D L R p H U V h x e u v) ∧
    (¬ M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      Stops M e ∨ Projected M κ μ T G π F d k s r D L R p H U V h x e u v)

theorem Runner.verdict (a₀ : Runner M F d W κ μ T P D η L R p H U V g G π)
    (res : Result M κ F d k r s T D η L R p H U V Q I A) :
    Verdict M κ μ G π F d k r s T D η L R p H U V Q I A := by
  intro x e u v hx he hu hv su sv h mh ev
  have c := res x e u v hx he hu hv su sv h mh ev
  have j := a₀.project (k := k) (r := r) (s := s) hx he hu hv su sv mh ev
  have l := a₀.project (k := k) (r := s) (s := r) hx he hu hv su sv mh ev
  exact ⟨c.1.trans j,c.2.1.trans j,c.2.2.trans (or_congr Iff.rfl l)⟩

def PairedGames (M : ZFCModel.{0}) (κ π F d W k r s Q J I A C : M.obj) :=
  ∃ μ T P D η L R p H U V g G, M.Map g (M.power M.omega) (M.power M.omega) ∧
    M.Map G T (M.power M.omega) ∧ Runner M F d W κ μ T P D η L R p H U V g G π ∧
    Safety.Decides M D η ∧ ReadsOutputs M D L R p H U V ∧
    (∀ I A, Safety.Lifts M D L R p H U V I A η) ∧
    Verdict M κ μ G π F d k r s T D η L R p H U V Q I A ∧
    Verdict M κ μ G π F d k s r T D η L R p H U V J I C

theorem games (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (onto : M.Onto d F M.omega) (wf : WF M F d W)
    (c : M.Card κ) (wk : M.mem M.omega κ) (grid : Grid M π)
    (du : Dual M κ π F d k r s Q J I A C) :
    PairedGames M κ π F d W k r s Q J I A C := by
  obtain ⟨μ,_,_,_,T,P,D,η,u₀,n,b',⟨p,H,U,V,L,R,_,rt,rd,ar,dec,o,lifts,pos,neg⟩,_⟩ := du
  obtain ⟨g,G,mg,mG,t,al⟩ := setup (shape_iff.mpr fun _ a => (b'.boards _).mp a) grid m inj onto
  have a : Runner M F d W κ μ T P D η L R p H U V g G π :=
    ⟨w,m,inj,onto,wf,Projection.measurable ⟨c,wk,μ,u₀⟩,c,wk,u₀,n,b',rt,rd,ar,grid,t,al⟩
  exact ⟨μ,T,P,D,η,L,R,p,H,U,V,g,G,mg,mG,a,dec,o,lifts,a.verdict pos,a.verdict neg⟩

end IU13B1.VisibleOrder
