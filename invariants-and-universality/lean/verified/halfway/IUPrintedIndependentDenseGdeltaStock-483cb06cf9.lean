import IUPrintedIndependentEndpointDispatch

universe u

namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching

open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Topology

/-- For an arbitrary source independent pair, the actual compatible
index reassignments meeting the prescribed test contain a dense G-delta.
The finite bottom conditions are imposed only for the displayed bank. -/
theorem printed_independent_reindex_denseGdelta
    {a : Ordinal.{u}} {L : LadderSystem.{u}}
    {S : PrintedSchedule L a} {k : Rank a} [Countable (Rank a)]
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (gap : PrintedWidthTwo (L:=L) a)
    (hDistinct : WholeTreePathsDistinct p)
    (hTrial : OrdinaryTrials S k p)
    (U : ℕ → Set (IndependentPairData (printedDiagramSpec S) k.1))
    (hOpen : ∀ n, IsOpen (U n))
    (hBottom : ∀ n, FiniteBottomSectionsFor p (U n))
    (V : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (hV : (⋂ n, U n) ⊆ V) :
    ∃ G : Set (Space (printedDiagramSpec S) k.1),
      IsGδ G ∧ Dense G ∧ G ⊆ (act p) ⁻¹' V :=
  reindexings_meet_fixed_open_bank p U hOpen
    (fun n => independent_finiteExtensionDensityFor p gap hDistinct hTrial
      (U n) (hOpen n) (hBottom n)) V hV

#print axioms printed_independent_reindex_denseGdelta

end InvariantsUniversality.Chapter4.Interval.IndependentMatching
