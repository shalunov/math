import IU13BViewsRows

namespace IU13B1.Views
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


def ReadsRow (M : ZFCModel.{0}) (κ D η z n A B U : M.obj) :=
  ∃ p, M.Map p A n ∧ ∀ R, M.sub R (M.power B) →
    (∃ E, M.sub E D ∧ Pulls M z n κ A p R E) ∧
    ∀ E, M.sub E D → Pulls M z n κ A p R E → (M.atPair η z E ↔ M.mem R U)

theorem Bundle.test (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ)
    (hz : M.mem z T) (ln : Length M z n) (hn : M.mem n M.omega)
    (e' : M.Map f A κ) (fin : M.AtMost A n) (rep : Shows M κ μ A B f U) :
    ReadsRow M κ D η z n A B U := by
  obtain ⟨p,m',k'⟩ := h'.labels_at o u₀ l w hz ln hn e' fin
  refine ⟨p,m',?_⟩
  intro R sub
  obtain ⟨E,d',pull,j'⟩ := k' R
  refine ⟨⟨E,d',pull⟩,?_⟩
  intro E' i' h
  have eq (s X) (a' : M.mem X μ) (u' : Rising M s n X) : M.atPair E' z s ↔ M.atPair E z s := by
    have t' := u'.weaken (u₀.sets _ a')
    obtain ⟨g,y',q'⟩ := compose m' t'.1
    exact (h s g t' y' q').trans (pull s g t' y' q').symm
  rw [rep, and_iff_right ((M.laws.power_spec _ _).mpr sub),←j',h'.row hz ln i',h'.row hz ln d']
  exact exists_congr fun X => and_congr_right fun k =>
    forall_congr' fun s => forall_congr' fun r => eq s X k r

theorem Bundle.recovers (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ)
    (a' : Sequence M F d π ρ κ μ B S i ν) (valid : Accept M F d π ρ x κ μ)
    (m₀ : M.Map d F M.omega) (inj : M.InjOn d F) (hn : M.mem n M.omega)
    (hz : M.mem z T) (ln : Length M z n) :
    ReadsRow M κ D η z n (M.app i n) B (M.app ν n) := by
  obtain ⟨f',mf,di⟩ := a'.samples valid hn
  exact h'.test o u₀ l w hz ln hn mf (bound (a'.2.2 _ hn).1 m₀ inj)
    (a'.shows m₀ inj o u₀ l w hn mf di)

end IU13B1.Views
