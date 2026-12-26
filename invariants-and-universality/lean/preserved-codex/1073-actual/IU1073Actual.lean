import IU1072Actual
import IU1073Dichotomy

/-! §10.7.3. Apply the checked fixed-input recovery theorem to the dichotomy. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- Keep the family determined by θ and all three of its properties.
The consumer does not need the certificate for the class enumeration. -/
theorem payload1072_for_dichotomy : Payload1072 := by
  intro S mS F hF mF cF
  obtain ⟨θ, hθ, bank⟩ := IU1072Actual.printed_payload_10_7_2 mS F hF mF cF
  clear hθ
  let ψ := IU1072Payload.printedUnaryFamily θ
  exact ⟨ψ, bank⟩

/-- The printed dichotomy for a countable Borel equivalence relation.
The class in the final conclusion may depend on the fixed base x. -/
theorem printed_dichotomy_10_7_3
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable)
    (f : Cantor → Y) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) :
    (ThinOnCone f ∨ ContainsCone {x | StableAt F f x}) ∧
    ¬ (ThinOnCone f ∧ ContainsCone {x | StableAt F f x}) ∧
    (ContainsCone {x | StableAt F f x} →
      ∃ b, ∀ x, physicalTapeReducesTo b x →
        ∃ y : Y, ∀ᵐ s ∂fairHaar, F (f (physicalInterleaveTape x s)) y) :=
  printed_dichotomy_10_7_3_of_payload payload1072_for_dichotomy F hF mF cF f mf hom

#check payload1072_for_dichotomy
#check printed_dichotomy_10_7_3
#print axioms payload1072_for_dichotomy
#print axioms printed_dichotomy_10_7_3

end InvariantsUniversality.InvariantChoice.FiniteSlices
