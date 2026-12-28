import IU13BClockTick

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


structure Arcs (M : ZFCModel.{0}) (D L R κ H : M.obj) : Prop where
  next : ∀ p q, M.mem p D → M.mem q D →
    (M.atPair L p q ↔ Tick M M.empty κ H p q ∧ ∃ x i, Connect M M.omega p q x i ∧ ¬M.mem i x) ∧
    (M.atPair R p q ↔ Tick M M.empty κ H p q ∧ ∃ x i, Connect M M.omega p q x i ∧ M.mem i x)

theorem arcs (M : ZFCModel.{0}) (D κ H : M.obj) : ∃ L R, Arcs M D L R κ H := by
  obtain ⟨L,l⟩ := M.relate D D (push M.empty (push κ (push H (M.env M.omega))))
    (fun s => Tick M (s 2) (s 3) (s 4) (s 0) (s 1) ∧
      ∃ x i, Connect M (s 5) (s 0) (s 1) x i ∧ ¬M.mem i x)
    (by repeat first | apply tick_def | apply connect_def | apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.neg | apply ZFCModel.D.atom)
  obtain ⟨R,r'⟩ := M.relate D D (push M.empty (push κ (push H (M.env M.omega))))
    (fun s => Tick M (s 2) (s 3) (s 4) (s 0) (s 1) ∧
      ∃ x i, Connect M (s 5) (s 0) (s 1) x i ∧ M.mem i x)
    (by repeat first | apply tick_def | apply connect_def | apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.atom)
  exact ⟨L,R,⟨fun _ _ a' b' => ⟨l.2 _ _ a' b',r'.2 _ _ a' b'⟩⟩⟩

end IU13B1.Clock
