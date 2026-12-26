import Manthe.Adapter

/-!
The adapter applies Manthe's Borel determinacy theorem to the full pruned
binary tree. Its strategy tables are read by the physical oracle in
`coneGameReply_native`. We specialize the resulting game argument to a
measurable degree-invariant payoff, leaving no determinacy premise.
-/

open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.SmoothFiber9416

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem borel_cone_dichotomy_1073
    (U : Set Cantor) (mU : MeasurableSet U)
    (hInv : ∀ x y, actualTapeDegreeSame x y → (x ∈ U ↔ y ∈ U)) :
    (∃ s : Cantor, ∀ c, physicalTapeReducesTo s c → c ∈ U) ∨
    (∃ s : Cantor, ∀ c, physicalTapeReducesTo s c → c ∉ U) :=
  native_borel_cone_dichotomy_of_borel_binary_determinacy
    actualBorelBinaryDeterminacy_from_pinned_Manthe U mU hInv

#print axioms borel_cone_dichotomy_1073

end InvariantsUniversality.InvariantChoice.FiniteSlices
