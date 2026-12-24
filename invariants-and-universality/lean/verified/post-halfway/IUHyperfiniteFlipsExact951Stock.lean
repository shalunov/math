import IUHyperfiniteSectionApproxStock
import IUHyperfiniteLimitStock

namespace InvariantsUniversality.HyperfiniteFlips
open Set MeasureTheory
open JPCube (Cantor fairHaar)

universe u

/-- Invariants and Universality, Theorem 9.5.1.
A Borel field of positive fair-coin sections admits a total Borel
selector which sends related inputs to finite-flip equivalent outputs.
The field may vary arbitrarily inside a class. -/
theorem selection_modulo_finite_flips_9_5_1 {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X} (hE : DJK.Hyperfinite E)
    {P : Set (X × Cantor)} (hP : MeasurableSet P)
    (hpos : ∀ x, 0 < fairHaar (Prod.mk x ⁻¹' P)) :
    ∃ g : X → Cantor, Measurable g ∧ (∀ x, (x,g x) ∈ P) ∧
      ∀ x y, E x y → TauCeti.eZero (g x) (g y) := by
  obtain ⟨K,hKB,hKP,hKc,hKpos⟩ :=
    exists_borel_positive_closed_subsections (μ := fairHaar) hP hpos
  obtain ⟨g,hgm,hgK,hgE⟩ := finite_flip_selector_of_closed_sections hE hKB hKc hKpos
  exact ⟨g,hgm,fun x => hKP (hgK x),hgE⟩

#print axioms selection_modulo_finite_flips_9_5_1
end InvariantsUniversality.HyperfiniteFlips
