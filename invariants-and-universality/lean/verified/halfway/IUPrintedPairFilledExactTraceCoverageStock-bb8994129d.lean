import IUPrintedPairFilledSeparatorTraceStock
import IUPrintedPairTypeSplitRosterStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

theorem printedPairFilled_old_image_of_rawTrace
    (x y z w : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i j : ℕ) (h : PrintedRawSuccessorTrace D r s hs hLt pa e (printedPairFilled S x z)
      (printedPairFilled S y w) i j) :
    (∃ k,i=printedPairAllOldSlot S r k) ↔ (∃ k,j=printedPairAllOldSlot S r k) := by
  have h₀ := printedPairFilled_trace_reads_control S x y z w r s hs hLt pa e i j h 0
  have h₁ := printedPairFilled_trace_reads_control S x y z w r s hs hLt pa e i j h 1
  have H : (printedPairSuccessorRead S (printedPairFilled S x z) r s hs hLt pa e i
      (printedPairAllControlSlot S s 1)=false) ↔
    (printedPairSuccessorRead S (printedPairFilled S y w) r s hs hLt pa e j
      (printedPairAllControlSlot S s 1)=false) :=
    Bool.eq_false_iff.trans ((not_congr h₁).trans Bool.eq_false_iff.symm)
  exact (printedPairFilled_old_successor_role S x z r s hs hLt pa e i).symm.trans
    ((and_congr h₀ H).trans (printedPairFilled_old_successor_role S y w r s hs hLt pa e j))

/-- Exhaustive all-rank one-way shared-trace coverage. The conjunction
is exact even when original lower rosters are incomparable. In
particular a missing lower value creates a genuinely missing upper
separator trace; on an included side only an old upper letter can
cause a failure. The proof uses the actual schedule spacing. -/
theorem printedPairFilled_successor_trace_coverage
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (r s : Rank a)
    (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec M.schedule).shape r=.successor ⟨s,hLt⟩ hs pa)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) :
    (∀ i,∃ j,PrintedRawSuccessorTrace (printedDiagramSpec M.schedule) r s hs hLt pa e
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) i j) ↔
    (∀ i,∃ j,PrintedRawSuccessorTrace (printedDiagramSpec M.schedule) r s hs hLt pa e x y i j) ∧
      (∀ i,∃ j,vertexEq (printedDiagramSpec M.schedule) x y s i j) := by
  let S := M.schedule
  let DD := printedDiagramSpec S
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let T := PrintedRawSuccessorTrace DD r s hs hLt pa e X Y
  let O := printedPairAllOldSlot S r
  let C := printedPairAllControlSlot S r
  let B := printedPairUpperSeparatorSlot S r
  have orig (i j) := printedPairFilled_old_rawTrace S hc x y z w r s hs hLt pa e i j
  have sep (i j) := printedPairFilled_separator_rawTrace M hc x y z w r s hs hLt pa e hPre i j
  change (∀ i,∃ j,T i j) ↔ _
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨j,hj⟩ := h (O i)
      obtain ⟨k,rfl⟩ := (printedPairFilled_old_image_of_rawTrace S x y z w r s hs hLt pa e _ _ hj).mp ⟨i,rfl⟩
      exact ⟨k,(orig i k).mp hj⟩
    · intro i
      obtain ⟨j,hj⟩ := h (B i)
      obtain ⟨k,rfl⟩ := (printedPairFilled_separator_image_of_trace S x y z w r s hs hLt pa e _ _ hj).mp ⟨i,rfl⟩
      exact ⟨k,(sep i k).mp hj⟩
  · rintro ⟨hO,hS⟩ i
    by_cases ho : ∃ j,i=O j
    · obtain ⟨j,rfl⟩ := ho
      obtain ⟨k,hk⟩ := hO j
      exact ⟨O k,(orig j k).mpr hk⟩
    by_cases hC : ∃ j,i=C j
    · obtain ⟨j,rfl⟩ := hC
      exact ⟨C j,printedPairRawTrace_of_vertexEq S hc X Y r s hs hLt pa e _ _
        ((printedPairFilled_control_unique S x z y w r j _).mpr rfl)⟩
    by_cases hB : ∃ j,i=B j
    · obtain ⟨j,rfl⟩ := hB
      obtain ⟨k,hk⟩ := hS j
      exact ⟨B k,(sep j k).mpr hk⟩
    have hF : printedPairActualMarkerSlot S r i∨printedPairFreeSlot S r i := by
      by_cases hm : printedPairActualMarkerSlot S r i
      · exact Or.inl hm
      · exact Or.inr ⟨ho,hC,hB,hm⟩
    have hEarlier (k : ParentSpec r) (hk : pa=some k) : k.rank.1.1<s.1 := by
      subst pa
      exact printedPair_successorParent_strict_before M r s hs hLt k e
    obtain ⟨j,hj⟩ := printedPairFilled_aux_mate_from_earlier S hc x y z w r s hs hLt pa e hEarlier hPre i hF
    exact ⟨j,printedPairRawTrace_of_vertexEq S hc X Y r s hs hLt pa e _ _ hj⟩

theorem printedPairFilled_splitPrivate_false (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (s : Rank a)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) :
    printedPhysicalSplitPrivate (printedDiagramSpec M.schedule)
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) s false=false ↔
      ∀ i,∃ j,vertexEq (printedDiagramSpec M.schedule) x y s i j :=
  (printedPhysicalSplitPrivate_false_eq_iff_roster_subset _ _ _ s
    ((printedPairFilled_prefix_iff M.schedule hc x y z w s.1).mpr hPre)).trans
    (printedPairFilled_roster_coverage M.schedule hc x y z w s hPre)

theorem printedPairFilled_splitPrivate_true (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (x y z w : Diagram (printedDiagramSpec M.schedule)) (s : Rank a)
    (hPre : Prefix (printedDiagramSpec M.schedule) s.1 x y) :
    printedPhysicalSplitPrivate (printedDiagramSpec M.schedule)
      (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) s true=false ↔
      ∀ j,∃ i,vertexEq (printedDiagramSpec M.schedule) x y s i j := by
  let S := M.schedule
  let DD := printedDiagramSpec S
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  have E := printedPhysicalSplitPrivate_true_eq_iff_roster_subset DD M.L hc X Y s
    ((printedPairFilled_prefix_iff S hc x y z w s.1).mpr hPre)
  have flip (x y : Diagram DD) :
      (∀ j,∃ i,vertexEq DD x y s i j) ↔ (∀ j,∃ i,vertexEq DD y x s j i) :=
    ⟨fun h j=>by obtain ⟨i,hi⟩ := h j; exact ⟨i,printedPair_value_flip S hc x y s i j hi⟩,
      fun h j=>by obtain ⟨i,hi⟩ := h j; exact ⟨i,printedPair_value_flip S hc y x s j i hi⟩⟩
  exact E.trans ((flip X Y).trans ((printedPairFilled_roster_coverage S hc y x w z s
    ((prefixEquivalence M.L hc DD s.1).symm hPre)).trans (flip x y).symm))

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_successor_trace_coverage
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_splitPrivate_true
