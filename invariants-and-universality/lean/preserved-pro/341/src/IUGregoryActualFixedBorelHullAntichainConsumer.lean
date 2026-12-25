import IUGregoryFragmentAntichain
import IUGregoryBorelHullSentenceStock

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
universe u

/-- A reflected original code and the actual no-proper-extension Γ
recipient supply the complete (2)→(3) coded range. The tagged tuples
still use the literal original point range and preserve both directions
of the initial equivalence. -/
theorem printed_borel_hull_and_gamma_produce_original_antichain
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (F : X→X→Prop) (g : X→ValueList) (mg : Measurable g)
    (red : ∀ x y,F x y↔range (g x)=range (g y))
    (b : EnumerationTest) (P : Fragment)
    (old : ∀ x,RawSatisfies (bitTape (Subtype.val : range (g x)→Cantor)) (borelHullSentence b))
    (small : ∀ (D : Type) (R : RelationTape D),RawSatisfies R (borelHullSentence b)→Countable D)
    (proper : ∀ S T : Set Cantor,
      RawSatisfies (bitTape (Subtype.val : S→Cantor)) (borelHullSentence b) →
      RawSatisfies (bitTape (Subtype.val : T→Cantor)) (borelHullSentence b) →
      ElementaryOn P S T → S≠T →
      ∃ (D : Type) (R : RelationTape D),¬Countable D ∧ RawSatisfies R (borelHullSentence b)) :
    ∃ f : X→ValueList,Measurable f ∧ AnalyticSet (range f) ∧
      (∀ x y,F x y↔range (f x)=range (f y)) ∧
      ∀ x y,range (f x)⊆range (f y)→F x y := by
  refine antichain_from_no_proper_elementaryOn F g mg red P ?_
  intro x y elementary
  by_contra different
  obtain ⟨D,R,hUnc,sat⟩ := proper (range (g x)) (range (g y))
    (old x) (old y) elementary different
  exact hUnc (small D R sat)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.printed_borel_hull_and_gamma_produce_original_antichain
