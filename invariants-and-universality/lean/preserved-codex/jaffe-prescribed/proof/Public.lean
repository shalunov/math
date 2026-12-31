import JaffePrescribed.Images

open MeasureTheory
open InvariantsUniversality.Transport.InvariantEntropy
open InvariantsUniversality.InvariantChoice.Jaffe.Prescribed
variable {X : Type*} [F : MeasurableSpace X] [StandardBorelSpace X]
  (R : X → X → Prop) (hm : MeasurableSet {z : X × X | R z.1 z.2}) (he : Equivalence R)
  (G : {m : MeasurableSpace X // m ≤ F})

include hm he in
theorem printed_client :
    allPriorsOriginalJaffeStrongDual R G ↔
      (∀ A : Set X, @MeasurableSet X G.val A →
        ∀ x y, R x y → (x ∈ A ↔ y ∈ A)) ∧
      (∀ (P : Measure X) [IsProbabilityMeasure P] (A : Set X),
        MeasurableSet A → (∀ x y, R x y → (x ∈ A ↔ y ∈ A)) →
          ∃ B : Set X, @MeasurableSet X G.val B ∧ A =ᵐ[P] B) := by
  rw [prescribed_iff hm he]
  refine and_congr_left' ⟨fun h A hA => (mem_invariants.mp (h _ hA)).2,?_⟩
  exact fun h A hA => mem_invariants.mpr ⟨G.property _ hA, h A hA⟩

include hm he in
theorem images_client :
    allPriorsOriginalJaffeStrongDual R G ↔
      ∀ P : ProbabilityMeasure X, eventImage P G = eventImage P (invariants R) :=
  prescribed_iff_images hm he G

#check printed_client
#check images_client
#print axioms printed_client
#print axioms images_client
