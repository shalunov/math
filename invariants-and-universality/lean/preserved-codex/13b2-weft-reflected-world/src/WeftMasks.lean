import WeftFrameValues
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

def programmed (V : ZFCModel.{0}) (X Y f D z : V.obj) :=
  ∀ p d, V.mem p X → V.mem d Y →
    (V.mem (V.app f (mask V p d)) z ↔ ¬V.atPair D p d)

theorem program_masks (H : Frame V δ X Y A f L K π) (D : V.obj) :
    ∃ z, V.mem z (C V) ∧ programmed V X Y f D z := by
  obtain ⟨z,h⟩ := V.cut V.omega
    (push X (push Y (push f (push D (V.env V.one)))))
    (fun s => ∃ p d q i, V.mem p (s 1) ∧ V.mem d (s 2) ∧
      q = V.ordered p d ∧ i = V.ordered (s 5) q ∧ V.atPair (s 3) i (s 0) ∧
      ¬V.atPair (s 4) p d) (by int16410)
  refine ⟨z,(V.laws.power_spec _ _).mpr (fun _ i => ((h _).mp i).1),?_⟩
  intro p d m b
  have w := socket_row H.all m b
  refine (h _).trans ⟨?_,fun l => ⟨(H.keys.2 _ w).1,p,d,_,_,m,b,rfl,rfl,(H.keys.2 _ w).2,l⟩⟩
  rintro ⟨_,p',d',_,_,m',b',rfl,rfl,k,q⟩
  have e := H.inj _ _ (socket_row H.all m' b') w (map_at H.keys k)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ordered_inj (M := V) e).2
  exact q

theorem mask_bit (H : Frame V δ X Y A f L K π) (m : V.mem p X) (b : V.mem d Y)
    (r : V.mem t (C V)) (j : JoinBits V π x z t) :
    (∃ n, V.mem n t ∧ V.atPair K (mask V p d) n) ↔ V.mem (V.app f (mask V p d)) z := by
  have u := socket_row H.all m b
  apply Iff.trans _ (right_row H.grid j (H.keys.2 _ u).1)
  refine exists_congr fun n => and_congr_right fun i => ?_
  apply (H.bits.2 _ _ u ((V.laws.power_spec _ _).mp r _ i)).trans
  refine ⟨?_,fun a => .inl ⟨_,_,rfl,(H.keys.2 _ u).2,a⟩⟩
  rintro (⟨_,_,_,h,w⟩|⟨_,_,h,_⟩)
  · rw [map_at H.keys h]
    exact w
  exact (one_ne_two V (ordered_inj (M := V) h).1).elim

end IU13B2.Dyadic.InternalTree.Loom
