module

public import SKR102OriginalLabeledTape

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro Finset
open scoped ENNReal BigOperators
namespace SK
open PhysicalRenewal.Mehl

private theorem r102_follow_labeled_bit {n : ℕ} (x : Cube n) (l : ℕ→Fin n) (j : Fin n) (k : ℕ) :
    r102FollowLabeledFlips x l k j=spinAfter (x j) (∑ i∈Finset.range k,if l i=j then 1 else 0) := by
  induction k with
  | zero => simp [r102FollowLabeledFlips,spinAfter]
  | succ k ih =>
    rw [r102FollowLabeledFlips,Micro.flip,ih,Finset.sum_range_succ]
    by_cases h : l k=j
    · rw [if_pos h,if_pos h.symm];rfl
    · rw [if_neg h,if_neg (Ne.symm h),add_zero]

/-- Exact crosswalk to Classical's sealed fixed physical oscillator
word. Its literal chronological coordinate flip states equal those
of the original tape, for any extension of the finite labels. -/
theorem r102_labeled_finish_eq_fixed_word {n k : ℕ} (x : Cube n)
    (l : ℕ→Fin n) (a : Fin k→ℝ) :
    finish x k (r102LabeledTape k (fun i=>l i.val) a)=r102FollowLabeledFlips x l k := by
  funext j
  rw [r102_labeled_finish_bit,r102_follow_labeled_bit,r102LabelHits,
    Fin.sum_univ_eq_sum_range (fun i=>if l i=j then (1:ℕ) else 0)]

theorem r102_timedHits_joined {n p q : ℕ} (τ u : ℝ)
    (l : Fin p→Fin n) (r : Fin q→Fin n) (d : (Fin p→ℝ)×(Fin q→ℝ)) (j : Fin n) :
    r102TimedLabelHits (Fin.append l r) (joinedPhysicalCutClock p q τ d) j u =
      r102TimedLabelHits l d.1 j u+r102TimedLabelHits r d.2 j (u-τ) := by
  simp only [r102TimedLabelHits,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    joinedPhysicalCutClock_start,joinedPhysicalCutClock_tail,←le_sub_iff_add_le]

/-- Pointwise recombination of every spin read of two original slabs.
The right-hand piece starts with the left-hand terminal spin and uses
the translated original times. This holds at the seam itself. -/
theorem r102_labeled_joined_path_eq_pieces {n p q : ℕ} {β τ : ℝ}
    (hτ : 0≤τ) (hτβ : τ≤β) (x : Cube n) (l : Fin p→Fin n) (r : Fin q→Fin n)
    (d : (Fin p→ℝ)×(Fin q→ℝ)) (hd : d.1∈strictAbsoluteCalendar p τ)
    (he : d.2∈strictAbsoluteCalendar q (β-τ)) (u : ℝ) :
    pathAt u x (p+q) (r102LabeledTape (p+q) (Fin.append l r) (joinedPhysicalCutClock p q τ d)) =
      if u≤τ then pathAt u x p (r102LabeledTape p l d.1)
      else pathAt (u-τ) (finish x p (r102LabeledTape p l d.1)) q (r102LabeledTape q r d.2) := by
  have mem := (absoluteCalendarSlice_rectangle hτ hτβ d.1 (fun i=>d.2 i+τ)).mpr
    ⟨hd,by simpa only [add_sub_cancel_right] using he⟩
  have hv := (r102_labeled_valid_calendar (Fin.append l r) (joinedPhysicalCutClock p q τ d) β).mpr mem.1
  have hl := (r102_labeled_valid_calendar l d.1 τ).mpr hd
  have hr := (r102_labeled_valid_calendar r d.2 (β-τ)).mpr he
  funext j
  rw [r102_labeled_pathAt_bit _ _ _ hv,r102_timedHits_joined]
  by_cases h : u≤τ
  · rw [if_pos h,r102_labeled_pathAt_bit _ _ _ hl]
    have ep (i : Fin q) : ¬(r i=j ∧ d.2 i≤u-τ) := by
      have hh := (((strictAbsoluteCalendar_iff _ _ _).mp he).1 i).1
      intro bad
      linarith only [h,hh,bad.2]
    simp [r102TimedLabelHits,ep]
  · rw [if_neg h,r102_labeled_pathAt_bit _ _ _ hr,r102_labeled_finish_bit,spinAfter_join_exact]
    have ep (i : Fin p) : d.1 i≤u :=
      (((strictAbsoluteCalendar_iff _ _ _).mp hd).1 i).2.le.trans (lt_of_not_ge h).le
    simp only [r102TimedLabelHits,r102LabelHits,ep,and_true]

end SK

#print axioms SK.r102_labeled_finish_eq_fixed_word
#print axioms SK.r102_timedHits_joined
#print axioms SK.r102_labeled_joined_path_eq_pieces

