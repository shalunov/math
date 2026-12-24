import IUPrintedTheorem411Stock
import IUHeadlineFiberAnalyticCanonizationAdapter

universe u v z f

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Ordinal Filter Topology MeasureTheory
open Chapter4.Interval

/-- Keep the entire prescribed-range, two-map conclusion of 4.1.1 for
analytic coarsenings, with the continuity-test premise proved. -/
theorem actualAnalytic_411_conclusion {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} [Countable ι] (K : ι→Chapter1.Relation (ActualDiagram M))
    (hK : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K)
    (V : Set (ActualDiagram M)) (hV : BaireMeasurableSet V) (hNV : ¬IsMeagre V) :
    PrintedTheorem411Conclusion (printedDiagramSpec M.schedule) K V := by
  let _ : Countable (Rank a) := hc
  exact printed_theorem_4_1_1 M.schedule ha M.finiteTails K hK.equivalence hK.coarser
    (actual_analytic_coarsening_continuousBP.{u,v,u+1} hc M hK) V hV hNV

/-- The verified 4.1.1 supplies exactly the product map needed by
the pre-existing analytic canonization adapter. -/
theorem actual_parameterized_bp_canonization_of_411 {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} [Countable ι] : ActualParameterizedBPCanonization.{u,v,u+1} M ι := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : Nonempty (ActualDiagram M) := ⟨diagramDefault (printedDiagramSpec M.schedule)⟩
  have hn : (univ : Set (ActualDiagram M))ᶜ∉residual _ := by
    rw [compl_univ]
    intro hm
    obtain ⟨G,hG,_,hDense⟩ := mem_residual.mp hm
    obtain ⟨x,hx⟩ := hDense.nonempty
    exact hG hx
  intro K hE hExt hB
  obtain ⟨j,hj,_,H,hMeas,_,_,_,hPrefix,hCompare⟩ := printed_theorem_4_1_1 M.schedule ha
    M.finiteTails K hE hExt hB univ isOpen_univ.baireMeasurableSet hn
  exact ⟨H,j,hMeas,fun i=>(hj i).1,hPrefix,hCompare⟩

/-- The previously conditional input shared by the downstream fiber results. -/
theorem actual_analytic_canonization_of_411 {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} [Countable ι] : ActualAnalyticCanonization M ι :=
  actual_analytic_canonization_from_parameterizedBP hc M
    (actual_parameterized_bp_canonization_of_411 hc ha M)

/-- Chapter 4, Theorem 4.3.1 (tf:all), without a canonization
or strictness hypothesis. -/
theorem printed_all_target_and_fiber_tests_4_3_1
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    {Y : Type z} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (R : Chapter1.Relation Y) (hc : Countable (Iio a)) (ha : 0<a)
    (hEqR : Equivalence R) (hR : AnalyticBorelGraph R) :
    PrintedAllTargetAndFiberTests.{u,z,f} M R :=
  printed_all_target_and_fiber_tests_4_3_1_of_canonization M R hc ha
    (actual_analytic_canonization_of_411 hc ha M) hEqR hR

/-- The same full conclusion at every positive countable ordinal, using
the explicitly constructed printed schedule. -/
theorem printed_all_target_and_fiber_tests_4_3_1_at_height {a : Ordinal.{u}}
    {Y : Type z} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (R : Chapter1.Relation Y) (hc : Countable (Iio a)) (ha : 0<a)
    (hEqR : Equivalence R) (hR : AnalyticBorelGraph R) :
    PrintedAllTargetAndFiberTests.{u,z,f} (instantiatedPrintedIntervalTheorem a hc) R :=
  printed_all_target_and_fiber_tests_4_3_1 (instantiatedPrintedIntervalTheorem a hc) R hc ha hEqR hR

#print axioms actualAnalytic_411_conclusion
#print axioms actual_analytic_canonization_of_411
#print axioms printed_all_target_and_fiber_tests_4_3_1
#print axioms printed_all_target_and_fiber_tests_4_3_1_at_height

end InvariantsUniversality.Chapter4.FiberTests
