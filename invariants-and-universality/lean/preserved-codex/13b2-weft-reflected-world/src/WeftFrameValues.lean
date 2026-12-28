import WeftJoinRows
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

theorem invert_ports (H : Frame V δ X Y A f L K π) (m : V.mem d X) (r : V.mem t (C V))
    (v : Settled V A L K t A F) : V.mem (invert V d) F ↔ ¬ V.mem (port V d) F := by
  have b := inner_slot H m
  have u := socket_neg H.all b
  apply (v.2 _ u).trans
  refine (and_iff_right ?_).trans (not_congr ?_)
  · rintro ⟨_,e,l⟩
    rcases (H.bits.2 _ _ u ((V.laws.power_spec _ _).mp r _ e)).mp l with ⟨_,_,q,_⟩|⟨_,_,q,rfl,_⟩
    · exact one_ne_two V (ordered_inj (M := V) q).1.symm
    obtain rfl := (ordered_inj (M := V) q).2
    exact not_outer H _ m
  constructor
  · rintro ⟨_,a,c,w⟩
    obtain ⟨_,rfl⟩ := (invert_edge H b a).mp c
    exact w
  exact fun w => ⟨_,socket_port H.all m,(invert_edge H b (socket_port H.all m)).mpr ⟨m,rfl⟩,w⟩

theorem invert_inputs (H : Frame V δ X Y A f L K π) (m : V.mem n V.omega) (r : V.mem t (C V))
    (v : Settled V A L K t A F) (y : JoinBits V π x z t) :
    V.mem (invert V (V.ordered δ n)) F ↔ ¬ V.mem n x := by
  have b := outer_slot H m
  have u := socket_neg H.all b
  apply (v.2 _ u).trans
  refine (and_iff_left ?_).trans (not_congr (Iff.trans ?_ (left_row H.grid y m)))
  · rintro ⟨_,a,c,_⟩
    exact not_outer H _ ((invert_edge H b a).mp c).1
  constructor
  · rintro ⟨i,e,l⟩
    rcases (H.bits.2 _ _ u ((V.laws.power_spec _ _).mp r _ e)).mp l with ⟨_,_,q,_⟩|⟨_,_,q,rfl,w⟩
    · exact (one_ne_two V (ordered_inj (M := V) q).1.symm).elim
    obtain rfl := (ordered_inj (M := V) (ordered_inj (M := V) q).2).2
    exact ⟨i,e,w⟩
  rintro ⟨i,e,l⟩
  exact ⟨_,e,(H.bits.2 _ _ u ((V.laws.power_spec _ _).mp r _ e)).mpr (.inr ⟨_,_,rfl,rfl,l⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
