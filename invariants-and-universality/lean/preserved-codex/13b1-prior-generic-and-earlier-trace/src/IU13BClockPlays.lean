import IU13BClockLift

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


def ReadsOutputs (M : ZFCModel.{0}) (D L R p H U V : M.obj) :=
  ∀ x b e u v, real M e → Path M D L R p x b → Tracks M H U V b e u v →
    ∃ a c, output M M.omega e u v a c

theorem reads_outputs (ar : Arcs M D L R κ H) (p U V : M.obj) :
    ReadsOutputs M D L R p H U V := by
  intro x b e u v he pt tk
  obtain ⟨f,sf⟩ := schedule_of_frequent he (outputs ar pt tk)
  obtain ⟨a,ha⟩ := make_read M sf u
  obtain ⟨b',hb⟩ := make_read M sf v
  exact ⟨a,b',f,sf,ha,hb⟩

def Board (M : ZFCModel.{0}) (κ D η : M.obj) :=
  ∃ p H U V L R, M.mem p D ∧ M.sub U H ∧ M.sub V H ∧ Readouts M D H U V ∧
    Arcs M D L R κ H ∧ Safety.Decides M D η ∧ ReadsOutputs M D L R p H U V ∧
    ∀ I A, Safety.Lifts M D L R p H U V I A η

theorem board (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (norm : Normal M κ μ) (wk : M.mem M.omega κ) : Board M κ D η := by
  obtain ⟨p,hp,r'⟩ := root h'
  obtain ⟨H,U,V,rd⟩ := readouts M D
  obtain ⟨L,R,ar⟩ := arcs M D κ H
  exact ⟨p,H,U,V,L,R,hp,rd.in_u,rd.in_v,rd,ar,h'.decisions c.1 u₀ norm wk,
    reads_outputs ar _ _ _,lifts h' c u₀ wk r' rd ar⟩

end IU13B1.Clock
