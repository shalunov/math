import IU1073Dichotomy

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices

#print Payload1072
#print ContainsCone
#print ThinOnCone
#print StableAt
#check printed_dichotomy_10_7_3_of_payload
#print axioms printed_dichotomy_10_7_3_of_payload

-- Check the conclusion again with its three predicates expanded.
example (hPayload : Payload1072)
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable)
    (f : Cantor → Y) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) :
    let A := ∃ b, ∀ y, {x | physicalTapeReducesTo b x ∧ f x = y}.Countable
    let B := ∃ b, ∀ x, physicalTapeReducesTo b x →
      ∀ᵐ s ∂fairHaar, F (f (physicalInterleaveTape x s)) (f x)
    (A ∨ B) ∧ ¬ (A ∧ B) ∧
    (B → ∃ b, ∀ x, physicalTapeReducesTo b x →
      ∃ y : Y, ∀ᵐ s ∂fairHaar, F (f (physicalInterleaveTape x s)) y) :=
  printed_dichotomy_10_7_3_of_payload hPayload F hF mF cF f mf hom
