import DropStrict

open Set Filter Function Pins
namespace IU355

theorem printed_pins_drop :
    Borel F ∧ (∀ a, IsMeagre {b | F.r b a}) ∧
    (∀ G : Set Y, G ∈ residual Y →
      ∃ f : Y → G, Continuous f ∧ Injective f ∧ ∀ a b, F.r (f a).val (f b).val ↔ F.r a b) ∧
    J1 = jump J0 ∧ Red F J1 ∧ Red J1 F ∧
    Borel FP ∧ Red FP J2 ∧ Red J2 FP ∧
    MeasurableSet H ∧ H ∈ residual W ∧ (∀ z w, FP.r z w → (z ∈ H ↔ w ∈ H)) ∧
    Borel FH ∧ Red FH J1 ∧ Red J1 FH ∧
    ¬ Red J2 J1 ∧ ¬ Red J2 FH ∧ ¬ Red FP FH :=
  ⟨mF,meagre,maintains,first_jump,tag_red,fixed_red,meas_jump F mF,
    lift_red tag_red,lift_red fixed_red,mH,residual_H,fun _ _ => invariant,
    meas_restrictE FP (meas_jump F mF) H,flat_red,single_red,strict_jump,
    fun e => strict_jump (e.trans flat_red),
    fun e => strict_jump ((lift_red fixed_red).trans (e.trans flat_red))⟩

end IU355
#print axioms IU355.printed_pins_drop
