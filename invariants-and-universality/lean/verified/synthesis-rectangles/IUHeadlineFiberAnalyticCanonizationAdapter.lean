import IUHeadlineFiberTestsWithStrictness
import IUAnalyticBairePullback

universe u v z

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Topology MeasureTheory Ordinal
open Chapter4.Interval

/-- The regularity premise actually printed before 4.1.1: every Polish test
    through a continuous map to two raw diagrams has the Baire property. -/
def ActualContinuousTestBP {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} (K : ι→Chapter1.Relation (ActualDiagram M)) : Prop :=
  ∀ (i : ι) (Z : Type z) [TopologicalSpace Z] [PolishSpace Z]
    (g : Z→ActualDiagram M×ActualDiagram M), Continuous g →
    BaireMeasurableSet (g ⁻¹' {p : ActualDiagram M×ActualDiagram M | K i p.1 p.2})

theorem actual_analytic_coarsening_continuousBP {a : Ordinal.{u}} (hc : Countable (Iio a))
    (M : InstantiatedPrintedIntervalTheorem a) {ι : Type v}
    {K : ι→Chapter1.Relation (ActualDiagram M)} (hK : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K) :
    ActualContinuousTestBP.{u,v,z} M K := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  intro i Z _ _ g hg
  exact AnalyticBaire.analytic_continuous_test_baire (hK.analytic i) hg

/-- The part of the actual parameterized 4.1.1 conclusion consumed downstream:
    take the nonmeager input to be all diagrams and forget injection and topology
    refinement after obtaining the single Borel map on the whole product. -/
def ActualParameterizedBPCanonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (ι : Type v) : Prop :=
  ∀ (K : ι→Chapter1.Relation (ActualDiagram M)),
    (∀ i,Equivalence (K i)) →
    (∀ i x y,ActualPrefix M a x y → K i x y) →
    ActualContinuousTestBP.{u,v,z} M K →
    ∃ (H : ActualDiagram M×(ℕ→Bool)→ActualDiagram M) (j : ι→Ordinal.{u}),
      Measurable H ∧ (∀ i,j i≤a) ∧
      (∀ s≤a,∀ p q,ActualPrefix M s (H p) (H q) ↔ ActualPrefix M s p.1 q.1) ∧
      (∀ i p q,K i (H p) (H q) ↔ ActualPrefix M (j i) p.1 q.1)

theorem actual_analytic_canonization_from_parameterizedBP
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} (h : ActualParameterizedBPCanonization.{u,v,z} M ι) :
    ActualAnalyticCanonization M ι := by
  intro K hK
  obtain ⟨H,j,mH,hj,hP,hCompare⟩ := h K hK.equivalence hK.coarser
    (actual_analytic_coarsening_continuousBP hc M hK)
  let g : ActualDiagram M→ActualDiagram M := fun x => H (x,fun _ => false)
  have mg : Measurable g := mH.comp (measurable_id.prodMk measurable_const)
  exact ⟨g,j,mg,hj,fun x y => (hP a le_rfl (x,fun _ => false) (y,fun _ => false)).symm,
    fun i x y => hCompare i (x,fun _ => false) (y,fun _ => false)⟩

#print axioms actual_analytic_coarsening_continuousBP
#print axioms actual_analytic_canonization_from_parameterizedBP
end InvariantsUniversality.Chapter4.FiberTests
