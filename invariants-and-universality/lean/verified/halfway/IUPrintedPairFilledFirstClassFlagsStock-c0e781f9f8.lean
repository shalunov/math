import IUPrintedPairFilledExactTraceCoverageStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

/-- Swapping whole normalized records interchanges the one-sided
class kinds without changing the underlying finite-word queries. -/
theorem printedPairFilled_rightOnly_swap {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (l q : ℕ) :
    PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h x y l q) .rightOnly ↔
      PrintedClassesOccur (printedPhysicalClassKey S hc E r s hs hlt p h y x q l) .leftOnly := by
  let D := printedDiagramSpec S
  rw [printedPhysicalClassKind_rightOnly_iff,printedPhysicalClassKind_leftOnly_iff]
  refine exists_congr fun i=>and_congr_right fun _=>not_congr (exists_congr fun j=>and_congr_right fun _=>?_ )
  constructor
  · intro he
    simpa only [D,printedSharedClassKey_swap_left,printedSharedClassKey_swap_right] using
      congrArg (fun f=>f ∘ printedPairedFiniteWord_swap D L hc y x s) he.symm
  · intro he
    simpa only [D,printedSharedClassKey_swap_left,printedSharedClassKey_swap_right] using
      congrArg (fun f=>f ∘ printedPairedFiniteWord_swap D L hc x y s) he.symm

theorem printedPairFilled_leftOnly_iff {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec M.schedule))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hlt⟩ hs p)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) (l q : ℕ)
    (hPar : PrintedPairedCatalogueParent M.schedule hc E r s hs hlt p h
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) l q) :
    PrintedClassesOccur (printedPhysicalClassKey M.schedule hc E r s hs hlt p h
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) l q) .leftOnly ↔
    ¬(∀ i,∃ j,PrintedRawSuccessorTrace (printedDiagramSpec M.schedule) r s hs hlt p h x y i j) ∨
    ¬(∀ i,∃ j,vertexEq (printedDiagramSpec M.schedule) x y s i j) := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  have hP : Prefix D s.1 X Y := (printedPairFilled_prefix_iff S hc x y z w s.1).mpr hPre
  have earlier (k : ParentSpec r) (hk : p=some k) : k.rank.1.1<s.1 := by
    subst p
    exact printedPair_successorParent_strict_before M r s hs hlt k h
  have aux :
      (∃ i,¬∃ j,PrintedRawSuccessorTrace D r s hs hlt p h X Y i j) ↔
      ¬(∀ i,∃ j,PrintedRawSuccessorTrace D r s hs hlt p h x y i j) ∨
      ¬(∀ i,∃ j,vertexEq D x y s i j) := by
    rw [←not_forall,printedPairFilled_successor_trace_coverage M hc x y z w r s hs hlt p h hPre,not_and_or]
  change _ ↔
      ¬(∀ i,∃ j,PrintedRawSuccessorTrace D r s hs hlt p h x y i j) ∨
      ¬(∀ i,∃ j,vertexEq D x y s i j)
  rw [←aux]
  by_cases hOld : ∀ i,∃ j,vertexEq D X Y s i j
  · exact printedPhysicalClassKind_leftOnly_iff_unmatched_rawTrace S hc E r s hs hlt p h
      X Y l q hPar hP earlier (printedLeftAlphabet_mates_iff_roster_subset D X Y s hP |>.mpr hOld)
  · have hn := (printedPairFilled_roster_coverage S hc x y z w s hPre).not.mp hOld
    obtain ⟨i,hi⟩ := aux.mpr (Or.inr hn)
    have hBad : (.actual r i : PrintedAlphabetName D r)∉PrintedNextSharedNamesLeft D r s hs hlt p h X Y := by
      rintro ⟨u,hu⟩
      cases u with
      | actual _ j =>
        exact hi ⟨j,(printedSharedLetter_actual_iff_rawTrace D M.L hc r s hs hlt p h X Y hP earlier i j).mp hu⟩
      | dummy _ => have hh := hu.1; simp [PrintedAlphabetName.successorTag] at hh
      | marker _ _ => have hh := hu.1; simp [PrintedAlphabetName.successorTag] at hh
    exact iff_of_true (printedPhysicalClassKind_leftOnly_of_unmatched_letter S hc E r s hs hlt p h
      X Y l q (.actual r i) hBad) ⟨i,hi⟩

theorem printedPairFilled_rightOnly_iff {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec M.schedule))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hlt⟩ hs p)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) (l q : ℕ)
    (hPar : PrintedPairedCatalogueParent M.schedule hc E r s hs hlt p h
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) l q) :
    PrintedClassesOccur (printedPhysicalClassKey M.schedule hc E r s hs hlt p h
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) l q) .rightOnly ↔
    ¬(∀ i,∃ j,PrintedRawSuccessorTrace (printedDiagramSpec M.schedule) r s hs hlt p h y x i j) ∨
    ¬(∀ i,∃ j,vertexEq (printedDiagramSpec M.schedule) y x s i j) := by
  rw [printedPairFilled_rightOnly_swap M.schedule hc]
  exact printedPairFilled_leftOnly_iff M hc E y x w z r s hs hlt p h
    ((prefixEquivalence M.L hc (printedDiagramSpec M.schedule) s.1).symm hPre) q l
    (printedPairedCatalogueParent_symm M.schedule hc E _ _ _ _ _ _ _ _ _ _ hPar)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_leftOnly_iff
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_rightOnly_iff
