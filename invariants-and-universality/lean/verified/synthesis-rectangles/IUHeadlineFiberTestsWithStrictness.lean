import IUFSStrictnessVirtualBaire
import IUChapter4HeadlineFiberTests

universe u v w z f

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Ordinal MeasureTheory
open Chapter4.Interval

/-- The pending strictness argument from the first downstream source is discharged
    by the exact countable-height Borel irreducibility theorem, not by an axiom. -/
theorem fsStrictBelow_of_countable {a : Ordinal.{u}} (hc : Countable (Iio a))
    (L : LadderSystem.{u}) : FSStrictBelow (a:=a) L := by
  intro s t _ hst ht
  exact VirtualBaire.fs_strict_of_lt L (countableOrdinalDown hc ht) hst

/-- Literal 1.3.1 consumer; ONLY actual simultaneous canonization remains upstream. -/
theorem printed_conditional_restrictions_1_3_1_of_canonization
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} {ρ : Type w} {X : Type*} {Y : ρ → Type z}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [∀ r, MeasurableSpace (Y r)] [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]
    (E : Chapter1.Relation X) (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))
    [Countable ι] [Nonempty ι] (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M ι)
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel)
    (hQ : ∀ r, Equivalence (Q r) ∧ AnalyticBorelGraph (Q r)) :
    PrintedConditionalRestrictions.{u,v,w,z,f} M E S T Q :=
  printed_conditional_restrictions_1_3_1_of_canonization_and_strictness M E S T Q
    hc ha hCan (fsStrictBelow_of_countable hc M.L) hE hQ

/-- Literal 4.3.1 consumer; only the singleton case of actual canonization
    remains upstream, with arbitrary analytic target preserved. -/
theorem printed_all_target_and_fiber_tests_4_3_1_of_canonization
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    {Y : Type z} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (R : Chapter1.Relation Y) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M Unit)
    (hEqR : Equivalence R) (hR : AnalyticBorelGraph R) :
    PrintedAllTargetAndFiberTests.{u,z,f} M R :=
  printed_all_target_and_fiber_tests_4_3_1_of_canonization_and_strictness M R hc ha hCan
    (fsStrictBelow_of_countable hc M.L) hEqR hR

#print axioms fsStrictBelow_of_countable
#print axioms printed_conditional_restrictions_1_3_1_of_canonization
#print axioms printed_all_target_and_fiber_tests_4_3_1_of_canonization
end InvariantsUniversality.Chapter4.FiberTests
