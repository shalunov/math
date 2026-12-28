import WeftWireBack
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

theorem frame_up (H : Frame V δ X Y A f L K π) (e : Inclusion V E) :
    Frame E (e.j δ) (e.j X) (e.j Y) (e.j A) (e.j f) (e.j L) (e.j K) (e.j π) := by
  have o : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have t : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ o)
  refine ⟨?_,?_,carrier_up e H.all,?_,?_,lift_inj e H.keys H.inj,?_,?_,grid_up H.grid e⟩
  · rw [← e.natural]
    exact lift_product e H.slots
  · rw [← e.natural,← e.succ]
    exact lift_product e H.inputs
  · unfold Count
    rw [← e.natural]
    exact lift_bound e H.small
  · rw [← e.natural]
    exact lift_map e H.keys
  · rw [← t,← o,← e.zero]
    exact relation_lift e H.wires (wire_back H e _ _ _)
  rw [← e.natural,← t,← o,← e.zero]
  exact relation_lift e H.bits (bit_back e H.keys _ _ _ _ _)

theorem inner_slot (H : Frame V δ X Y A f L K π) (m : V.mem p X) : V.mem p Y := by
  obtain ⟨_,_,l,v,rfl⟩ := (H.slots _).mp m
  exact (H.inputs _).mpr ⟨_,_,(V.mem_succ _ _).mpr (.inl l),v,rfl⟩

theorem outer_slot (H : Frame V δ X Y A f L K π) (m : V.mem i V.omega) :
    V.mem (V.ordered δ i) Y :=
  (H.inputs _).mpr ⟨_,_,(V.mem_succ _ _).mpr (.inr rfl),m,rfl⟩

theorem not_outer (H : Frame V δ X Y A f L K π) (i : V.obj) : ¬ V.mem (V.ordered δ i) X := by
  intro p
  obtain ⟨_,_,v,_,q⟩ := (H.slots _).mp p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
  exact not_self v

end IU13B2.Dyadic.InternalTree.Loom
