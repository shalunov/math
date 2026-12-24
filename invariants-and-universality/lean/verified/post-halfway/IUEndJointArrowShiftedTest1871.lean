import IUEndJointArrowTailKeep1871
import IUPrintedArrowCanonicalTestStock

universe u v
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order
open Chapter4 Chapter4.Interval Chapter4.Interval.ErasureNames Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

variable {a cut : Ordinal.{u}} (hu : cut≤a)
variable (M : InstantiatedPrintedIntervalTheorem a) [Countable (Rank a)]
local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D

omit [Countable (Rank a)] in
theorem jointPairSymbolRank_above (z : Pair) (h : ActualPrefix M cut z.1.1 z.1.2) :
    cut≤(printedPairSymbol M.schedule z).1.1.1 := by
  let s := printedPairSymbol M.schedule z
  exact le_of_not_gt (fun hr =>
    ((printedPairSymbol_fibre M.schedule z s).mp rfl).1.2 (h s.1.1 hr))

def jointArrowTest {p : ℕ} (hp : 0<p) (part : Rank (a-cut)→Fin p) : Pair→Fin p :=
  shiftedJointSymbolColor hu (⟨0,hp⟩ : Fin p) (arrowCanonicalSymbolColor hp part) ∘
    printedPairSymbol M.schedule

theorem jointArrowTest_valid {p : ℕ} (hp : 0<p) (part : Rank (a-cut)→Fin p) :
    PrintedPairColoringValid M (jointArrowTest hu M hp part) := by
  let q := shiftedJointSymbolColor hu (⟨0,hp⟩ : Fin p) (arrowCanonicalSymbolColor hp part)
  constructor
  · exact (measurable_of_countable q).comp (printedPairSymbol_measurable M.schedule inferInstance)
  · exact ⟨fun z t hx hy=>congrArg q (printedPairSymbol_invariance M.schedule inferInstance z t hx hy),
      fun z t hx hy=>congrArg q (printedPairSymbol_symm M.schedule inferInstance z t hx hy)⟩

def jointArrowFullPart {p : ℕ} (hp : 0<p) (part : Rank (a-cut)→Fin p) (r : Rank a) : Fin p :=
  if hr : cut≤r.1 then part (jointTailRankRead r hr) else ⟨0,hp⟩

omit [Countable (Rank a)] in
theorem jointArrowTest_eq_on_prefix {p : ℕ} (hp : 0<p) (part : Rank (a-cut)→Fin p)
    (z : Pair) (h : ActualPrefix M cut z.1.1 z.1.2) :
    jointArrowTest hu M hp part z =
      arrowCanonicalActualColor M hp (jointArrowFullPart hp part) z := by
  let s := printedPairSymbol M.schedule z
  have hCut : cut≤s.1.1.1 := jointPairSymbolRank_above M z h
  change shiftedJointSymbolColor hu _ (arrowCanonicalSymbolColor hp part) s=
    arrowCanonicalSymbolColor hp (jointArrowFullPart hp part) s
  rw [shiftedJointSymbolColor,dite_eq_left hCut]
  unfold arrowCanonicalSymbolColor jointArrowFullPart
  change (if s.1.2=.incomparable then part (jointTailRankRead s.1.1 hCut)
    else arrowNextColor hp (part (jointTailRankRead s.1.1 hCut))) = _
  rw [dite_eq_left hCut]

/-- A fixed shifted coloring gives the exact comparable-incomparable
pattern at full height with only the tail's chosen color retained. -/
theorem jointArrowTest_pattern {p : ℕ} (hp : 2≤p) (part : Rank (a-cut)→Fin p)
    (s : Fin p) (B : Set (ActualDiagram M))
    (hPrefix : ∀ x∈B,∀ y∈B,ActualPrefix M cut x y)
    (hMono : ∀ z : Pair,z.1.1∈B→z.1.2∈B→jointArrowTest hu M (by omega) part z=s) :
    ComparableDifferencePattern (arrowReadRaw M '' B) (jointArrowKeep hu {r | part r=s}) := by
  let q := jointArrowFullPart (by omega : 0<p) part
  have hFull : ∀ z : Pair,z.1.1∈B→z.1.2∈B→
      arrowCanonicalActualColor M (by omega) q z=s := by
    intro z hx hy
    rw [←jointArrowTest_eq_on_prefix hu M (by omega) part z (hPrefix _ hx _ hy)]
    exact hMono z hx hy
  have hPat := arrowColor_classifies_firsts M hp q s B hFull
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r hr
  have hu' : cut≤r.1 := le_of_not_gt (fun h =>
    hr.2 ((arrowRawRoster_iff M x y r).mp (hPrefix x hx y hy r h)))
  have hEq : r∈jointArrowKeep hu {r | part r=s} ↔ r∈{r | q r=s} := by
    rw [jointArrowKeep_mem hu hu']
    change (part (jointTailRankRead r hu')=s) ↔ q r=s
    simp only [q,jointArrowFullPart,dite_eq_left hu']
  obtain ⟨h₁,h₂⟩ := hPat _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r hr
  exact ⟨fun h=>h₁ (hEq.mp h),fun h=>h₂ (fun h'=>h (hEq.mpr h'))⟩

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.jointArrowTest_pattern
