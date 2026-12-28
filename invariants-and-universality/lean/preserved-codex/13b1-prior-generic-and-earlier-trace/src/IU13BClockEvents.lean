import IU13BClockPlays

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


def Pullback (M : ZFCModel.{0}) (κ n m z z₀ p E R : M.obj) :=
  ∀ s t, Rising M s n κ → Rising M t m κ → Change M t p s →
    (M.atPair E z s ↔ M.atPair R z₀ t)

theorem pullback (h' : Bundle M κ μ T P D η)
    (hn : M.mem n M.omega) (hm : M.mem m M.omega) (z : M.obj)
    (hy : M.mem z₀ T) (p' : Rising M p n m) (E : M.obj) :
    ∃ R, M.sub R D ∧ Pullback M κ n m z z₀ p E R := by
  obtain ⟨S,j'⟩ := M.cut (M.power P) (push E (M.env z))
    (fun s => M.atPair (s 1) (s 2) (s 0)) (by int16410)
  obtain ⟨R,su,ev⟩ := h'.event hy hm p'.1 S
  refine ⟨R,su,?_⟩
  intro s t rs rt c'
  rw [ev t s rt rs.1 c',j']
  have mem := graph_member h'.labels (M.omega_ord.1 _ hn) rs.1
  exact ⟨fun v' => ⟨mem,v'⟩,And.right⟩


end IU13B1.Clock
