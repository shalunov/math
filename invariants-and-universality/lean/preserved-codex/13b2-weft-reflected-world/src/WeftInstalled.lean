import WeftMasks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}

theorem mask_state (H : Frame V δ X Y A f L K π) (m : V.mem p X) (b : V.mem d Y)
    (r : V.mem t (C V)) (j : JoinBits V π x z t) (q : programmed V X Y f D z)
    (v : Settled V A L K t A F) :
    V.mem (mask V p d) F ↔ V.atPair D p d ∧ ¬V.mem (invert V d) F := by
  apply (v.2 _ (socket_row H.all m b)).trans
  unfold Dark
  rw [mask_bit H m b r j,q _ _ m b,not_not]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨_,a,c,w⟩
    obtain rfl := (mask_edge H m b a).mp c
    exact w
  have y := socket_neg H.all b
  exact fun w => ⟨_,y,(mask_edge H m b y).mpr rfl,w⟩

theorem installed (H : Frame V δ X Y A f L K π) (m : V.mem p X) (r : V.mem t (C V))
    (j : JoinBits V π x z t) (q : programmed V X Y f D z) (v : Settled V A L K t A F) :
    V.mem (port V p) F ↔
      ¬∃ d, V.mem d Y ∧ descends V δ p d ∧ V.atPair D p d ∧ ¬V.mem (invert V d) F := by
  apply (port_state H m r v).trans
  exact not_congr (exists_congr fun _ => and_congr_right fun b =>
    and_congr_right fun _ => mask_state H m b r j q v)

structure Positions (V : ZFCModel.{0}) (A₁ L₁ δ X g : V.obj) : Prop where
  graph : V.Map g A₁ X
  distinct : V.InjOn g A₁
  lower : ∀ i j, V.mem i A₁ → V.mem j A₁ → V.atPair L₁ i j →
    descends V δ (V.app g i) (V.app g j)

end IU13B2.Dyadic.InternalTree.Loom
