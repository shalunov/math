import IUPrintedBoundaryGdelta
import IUFsigmaClosedRect

namespace InvariantsUniversality.Chapter4.Eggleston

open Set MeasureTheory
open JPCube (fairHaar)

theorem printed_boundary_closed_null_full_4_7_2 :
    (∃ G : Set (Cantor×Cantor), IsGδ G ∧
      (∀ a : Cantor, ¬InCompactNullSigmaIdeal {x | (a,x)∈G}) ∧
      ∀ A B : Set Cantor, (∃ a∈A, ∃ b∈A, a≠b) → B.Nonempty → ¬ A×ˢB⊆G) ∧
    ∀ G : Set (Cantor×Cantor), IsCantorPlaneFσ G → ¬InCountableCompactNullProductIdeal G →
      ∃ A B : Set Cantor, Perfect A ∧ A.Nonempty ∧ MeasurableSet A ∧ MeasurableSet B ∧
        0<fairHaar B ∧ A×ˢB⊆G :=
  ⟨printed_boundary_at_closed_null_ideal_Gdelta, fun _ => closedNull_Fsigma_outside_product_ideal⟩

#print axioms printed_boundary_closed_null_full_4_7_2

end InvariantsUniversality.Chapter4.Eggleston
