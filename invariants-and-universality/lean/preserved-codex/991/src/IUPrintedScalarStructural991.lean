import IU991Structural
import IU991Scalar
import IU991Unary

/-! Invariants and Universality, printed Theorem 9.9.1 (inv:collision).
Source/InvariantChoice.tex lines 2437–2506. -/

namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott

/-- Scalar and structural matches. The Borel coupling itself supplies
both marginal probabilities, the conditional kernel and the L² operator.
The required inhabitance of Y follows from its marginal probability. -/
theorem printed_theorem_9_9_1 {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (π : Measure (X × Y)) [IsProbabilityMeasure π] :
    letI : Nonempty Y := nonempty_of_isProbabilityMeasure π.snd
    (ScalarCollisionSafe π ↔ ConditionalAtomsSafe π) ∧
    (ConditionalAtomsSafe π ↔ StructuralMatches π) ∧
    (StructuralMatches π ↔ ScalarCollisionSafe π) ∧
    (IsCompactOperator (markovOp π) →
      ScalarCollisionSafe π ∧ ConditionalAtomsSafe π ∧ StructuralMatches π) := by
  let : Nonempty Y := nonempty_of_isProbabilityMeasure π.snd
  have h12 := scalar_implies_conditional π
  have h21 := conditional_atoms_imply_scalar_safe π
  have h23 := conditional_implies_structural π
  have h31 := structural_implies_scalar π
  refine ⟨⟨h12,h21⟩, ⟨h23,fun h => h12 (h31 h)⟩, ⟨h31,fun h => h23 (h12 h)⟩, ?_⟩
  intro hc
  have h2 := compact_markov_implies_conditionalAtoms π hc
  exact ⟨h21 h2,h2,h23 h2⟩

#print realAtoms
#print ScalarCollisionSafe
#print ConditionalAtomsSafe
#print Word
#print Diagram
#print Isomorphic
#print StructuralMatches
#print matchSet
#print commonTypes
#print typeCell
#print typeRect
#print markovOp
#check printed_theorem_9_9_1
#print axioms same_type
#print axioms compact_markov_implies_conditionalAtoms
#print axioms conditional_atoms_imply_scalar_safe
#print axioms printed_theorem_9_9_1

end InvariantsUniversality.StructuralCollision
