module

public import SKR102OriginalLabeledCutLaw
public import SKR102OriginalLabeledPieces
import all SKR102OriginalLabeledPieces
public import SKOriginalRealClockAction

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators
namespace SK
open PhysicalRenewal.Mehl

private theorem r102_calendar_index {n : ℕ} {b : ℝ} {a : Fin n→ℝ}
    (ha : a∈strictAbsoluteCalendar n b) (i : Fin (n+1)) {t : ℝ}
    (ht : t∈actualOpenClockCell (absoluteCalendarGaps n b a) i) (k : Fin n) :
    a k ≤ t ↔ k.val < i.val := by
  let g := absoluteCalendarGaps n b a
  have hm := ((strictAbsoluteCalendar_iff n b a).mp ha).2.monotone
  have hl (j : Fin (n+1)) (hL : ringCellStart g j<t) (h : k.val<j.val) : a k<t := by
    revert hL h
    refine Fin.cases (motive:=fun j=>ringCellStart g j<t→k.val<j.val→a k<t)
      (fun _ hh=>False.elim ?_) (fun l hL hk=>?_) j
    · exact Nat.not_lt_zero _ hh
    · have h : a l<t := by
        rwa [show ringCellStart g l.succ=a l from absoluteCalendarGaps_start_at_jump n b a l] at hL
      exact (hm (show k≤l from Nat.lt_succ_iff.mp hk)).trans_lt h
  have hr (j : Fin (n+1)) (hR : t<ringCellStart g j+g j) (h : j.val≤k.val) : t<a k := by
    revert hR h
    refine Fin.lastCases (motive:=fun j=>t<ringCellStart g j+g j→j.val≤k.val→t<a k)
      (fun _ hh=>False.elim ?_) (fun l hR hk=>?_) j
    · exact Nat.not_le_of_lt k.isLt hh
    · rw [←ringCellStart_succ_eq_next,
        show ringCellStart g l.succ=a l from absoluteCalendarGaps_start_at_jump n b a l] at hR
      exact hR.trans_le (hm (show l≤k from hk))
  exact ⟨fun h=>by
      by_contra e
      exact (not_lt_of_ge h) (hr i ht.2 (le_of_not_gt e)),
    fun h=>(hl i ht.1 h).le⟩

private theorem r102_timedHits_prefix {N n : ℕ} {b : ℝ} {a : Fin n→ℝ}
    (ha : a∈strictAbsoluteCalendar n b) (i : Fin (n+1)) {t : ℝ}
    (ht : t∈actualOpenClockCell (absoluteCalendarGaps n b a) i)
    (L : ℕ→Fin N) (j : Fin N) :
    r102TimedLabelHits (fun k=>L k.val) a j t =
      ∑ k∈Finset.range i.val,if L k=j then (1:ℕ) else 0 := by
  unfold r102TimedLabelHits
  simp_rw [r102_calendar_index ha i ht]
  rw [Finset.sum_fin_eq_sum_range]
  let W (k : ℕ) : ℕ := if L k=j then 1 else 0
  trans (∑ k∈Finset.range n, if k < i.val then W k else 0)
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range.mp hk,dif_pos,W]
    by_cases h : k < i.val <;> simp [h]
  · rw [←Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    have hin : i.val≤n := Nat.lt_succ_iff.mp i.isLt
    omega

open Lean in
macro "wordPrivate " f:ident : term =>
  pure (mkIdent (((Lean.Name.num `_private.SKR102OriginalLabeledPieces 0) ++ `SK) ++ f.getId))

/-- Exact physical spin during the numbered positive gap, using the
actual site sequence in the sealed fixed oscillator word. -/
theorem r102_labeled_slab_state_on_cell {N n : ℕ} {b : ℝ} {a : Fin n→ℝ}
    (ha : a∈strictAbsoluteCalendar n b) (x : Cube N) (L : ℕ→Fin N) (i : Fin (n+1))
    {t : ℝ} (ht : t∈actualOpenClockCell (absoluteCalendarGaps n b a) i) :
    pathAt t x n (r102LabeledTape n (fun k=>L k.val) a)=r102FollowLabeledFlips x L i := by
  funext j
  rw [r102_labeled_pathAt_bit _ _ _ ((r102_labeled_valid_calendar _ _ b).mpr ha),
    r102_timedHits_prefix ha i ht L j, (wordPrivate r102_follow_labeled_bit)]

/-- Exact positive intervals including the last gap to the slab seam. -/
def r102PositiveSlabGaps {n : ℕ} {b : ℝ} {a : Fin n→ℝ}
    (hb : 0<b) (ha : a∈strictAbsoluteCalendar n b) (i : ℕ) : {t : ℝ // 0<t} :=
  if h : i<n+1 then ⟨absoluteCalendarGaps n b a ⟨i,h⟩,absoluteCalendarGaps_pos n hb ha ⟨i,h⟩⟩
  else ⟨1,by norm_num⟩

theorem r102_positive_slab_gap_at {n : ℕ} {b : ℝ} {a : Fin n→ℝ}
    (hb : 0<b) (ha : a∈strictAbsoluteCalendar n b) (i : Fin (n+1)) :
    (r102PositiveSlabGaps hb ha i.val : ℝ)=absoluteCalendarGaps n b a i := by
  simp only [r102PositiveSlabGaps,dif_pos i.isLt]

theorem r102_positive_slab_clock_total {n : ℕ} {b : ℝ} {a : Fin n→ℝ}
    (hb : 0<b) (ha : a∈strictAbsoluteCalendar n b) :
    orderedClockSum (fun k=>(r102PositiveSlabGaps hb ha k:ℝ)) n=b := by
  unfold orderedClockSum
  rw [←Fin.sum_univ_eq_sum_range (fun k=>((r102PositiveSlabGaps hb ha k:ℝ)))]
  simp_rw [r102_positive_slab_gap_at]
  exact absoluteCalendarGaps_total n b a

end SK

#print axioms SK.r102_labeled_slab_state_on_cell
#print axioms SK.r102_positive_slab_clock_total
