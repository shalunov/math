module
import JaffePrescribed.Images
import all JaffeInvariantEntropyFinal

open MeasureTheory Set
open scoped ENNReal
open InvariantsUniversality.Transport.InvariantEntropy
open InvariantsUniversality.Transport.EntropyEnvelope
open InvariantsUniversality.InvariantChoice.Jaffe.Prescribed

-- The original all-marginals problem with all events and both extrema written out.
-- Every physical law has the two prescribed marginals.
theorem original_max_min_iff {X : Type*} [F : MeasurableSpace X] [StandardBorelSpace X]
    (R : X → X → Prop) (hm : MeasurableSet {z : X × X | R z.1 z.2}) (he : Equivalence R)
    (G : {m : MeasurableSpace X // m ≤ F}) :
    (∀ μ ν : ProbabilityMeasure X,
      ∃ v : ℝ≥0∞,
        IsGreatest {w | ∃ S : Set X, @MeasurableSet X G.val S ∧
          w = ENNReal.ofReal |μ.val.real S - ν.val.real S|} v ∧
        IsLeast (range (fun ρ : {p : Measure (X × X) // p.fst = μ.val ∧ p.snd = ν.val} =>
          1 - ρ.val {z : X × X | R z.1 z.2})) v) ↔
      ∀ P : ProbabilityMeasure X, eventImage P G = eventImage P (invariants R) :=
  prescribed_iff_images hm he G

#check original_max_min_iff
#check prescribed_iff
#check prescribed_iff_images
#check subfield_le_invariants
#check simultaneous_version
#check original_loss
#check eventClass_eq_iff
#check eventImage_subset_iff
#check pointwise_iff_images
#print allPriorsOriginalJaffeStrongDual
#print EntropyCouplings
#print invariants
#print probabilityAlgebra
#print eventClass
#print eventImage
#print axioms original_max_min_iff
#print axioms prescribed_iff
#print axioms prescribed_iff_images
#print axioms subfield_le_invariants
#print axioms simultaneous_version
#print axioms original_loss
#print axioms eventClass_eq_iff
#print axioms eventImage_subset_iff
#print axioms pointwise_iff_images
