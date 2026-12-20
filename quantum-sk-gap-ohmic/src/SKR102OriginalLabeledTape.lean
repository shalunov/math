module

public import SKOneTapeOriginalClosedLaw
public import SKOriginalCountingMixtureLaw
public import SKR102FixedLabeledOscillatorWord

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro Finset
open scoped ENNReal BigOperators
namespace SK
open PhysicalRenewal.Mehl

/-- Literal total-event original Dyson tape: every label and every
physical jump time are retained in their chronological order. -/
def r102LabeledTape {n : ℕ} : (k : ℕ) → (Fin k→Fin n) → (Fin k→ℝ) → Tape n k
  | 0, _, _ => PUnit.unit
  | k+1, l, a => (l 0,a 0,r102LabeledTape k (fun i=>l i.succ) (fun i=>a i.succ))

theorem r102_labeled_tape_meas {n : ℕ} (k : ℕ) (l : Fin k→Fin n) :
    Measurable (r102LabeledTape k l) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_const.prodMk ((measurable_pi_apply 0).prodMk
      ((ih fun i=>l i.succ).comp (Measurable.of_eval (fun i=>measurable_pi_apply i.succ))))

private theorem r102_labeled_valid_one {n : ℕ} (k : ℕ) (l : Fin k→Fin n) (a : Fin k→ℝ)
    (β s : ℝ) :
    valid β s k (r102LabeledTape k l a) ↔
      valid β s k (r102LabeledTape k (fun _=>0 : Fin k→Fin 1) a) := by
  induction k generalizing s with
  | zero => exact Iff.rfl
  | succ k ih =>
    change (s<a 0 ∧ a 0<β ∧ valid β (a 0) k
      (r102LabeledTape k (fun i=>l i.succ) (fun i=>a i.succ))) ↔
      (s<a 0 ∧ a 0<β ∧ valid β (a 0) k
      (r102LabeledTape k (fun _=>0 : Fin k→Fin 1) (fun i=>a i.succ)))
    rw [ih]

private theorem r102_one_tapeTimes_encoder (k : ℕ) (a : Fin k→ℝ) :
    oneTapeTimes k (r102LabeledTape k (fun _=>0 : Fin k→Fin 1) a)=a := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    change Fin.cons (a 0) (oneTapeTimes k (r102LabeledTape k (fun _=>0 : Fin k→Fin 1)
      (fun i=>a i.succ)))=a
    rw [ih]
    ext i
    exact Fin.cases rfl (fun _=>rfl) i

theorem r102_labeled_valid_iff {n k : ℕ} (l : Fin k→Fin n) (a : Fin k→ℝ)
    (β s : ℝ) :
    valid β s k (r102LabeledTape k l a) ↔ (∀ i,a i∈Ioo s β) ∧ StrictMono a := by
  rw [r102_labeled_valid_one,one_valid_iff,r102_one_tapeTimes_encoder]

theorem r102_labeled_valid_calendar {n k : ℕ} (l : Fin k→Fin n) (a : Fin k→ℝ)
    (β : ℝ) :
    valid β 0 k (r102LabeledTape k l a) ↔ a∈strictAbsoluteCalendar k β :=
  (r102_labeled_valid_iff l a β 0).trans (strictAbsoluteCalendar_iff _ _ _).symm

def r102LabelHits {n k : ℕ} (l : Fin k→Fin n) (j : Fin n) : ℕ :=
  ∑ i,if l i=j then 1 else 0

def r102TimedLabelHits {n k : ℕ} (l : Fin k→Fin n) (a : Fin k→ℝ)
    (j : Fin n) (u : ℝ) : ℕ :=
  ∑ i,if l i=j ∧ a i≤u then 1 else 0

theorem r102_labeled_finish_bit {n k : ℕ} (x : Cube n) (l : Fin k→Fin n)
    (a : Fin k→ℝ) (j : Fin n) :
    finish x k (r102LabeledTape k l a) j=spinAfter (x j) (r102LabelHits l j) := by
  induction k generalizing x with
  | zero => simp [finish,r102LabelHits,spinAfter]
  | succ k ih =>
    change finish (Micro.flip (l 0) x) k (r102LabeledTape k (fun i=>l i.succ) (fun i=>a i.succ)) j=_
    rw [ih]
    unfold r102LabelHits
    rw [Fin.sum_univ_succ]
    by_cases h : l 0=j
    · rw [if_pos h,Micro.flip,if_pos h.symm,one_spinAfter_not,Nat.add_comm]
      rfl
    · rw [if_neg h,Micro.flip,if_neg (Ne.symm h),zero_add]

theorem r102_labeled_finish_iff_even {n k : ℕ} (x : Cube n) (l : Fin k→Fin n)
    (a : Fin k→ℝ) :
    finish x k (r102LabeledTape k l a)=x ↔ ∀ j,Even (r102LabelHits l j) := by
  constructor
  · intro h j
    exact (exact_spin_calendar_closes_iff_even _ _).mp
      ((congrFun h j).symm.trans (r102_labeled_finish_bit x l a j))
  · intro h
    funext j
    exact (r102_labeled_finish_bit x l a j).trans
      ((exact_spin_calendar_closes_iff_even (x j) _).mpr (h j)).symm

theorem r102_labeled_pathAt_bit {n k : ℕ} {s β : ℝ} (x : Cube n)
    (l : Fin k→Fin n) (a : Fin k→ℝ) (ha : valid β s k (r102LabeledTape k l a))
    (j : Fin n) (u : ℝ) :
    pathAt u x k (r102LabeledTape k l a) j=spinAfter (x j) (r102TimedLabelHits l a j u) := by
  induction k generalizing x s with
  | zero => simp [pathAt,r102TimedLabelHits,spinAfter]
  | succ k ih =>
    change s<a 0 ∧ a 0<β ∧ valid β (a 0) k
      (r102LabeledTape k (fun i=>l i.succ) (fun i=>a i.succ)) at ha
    change (if u<a 0 then x else pathAt u (Micro.flip (l 0) x) k
      (r102LabeledTape k (fun i=>l i.succ) (fun i=>a i.succ))) j=_
    unfold r102TimedLabelHits
    rw [Fin.sum_univ_succ]
    by_cases h : u<a 0
    · rw [if_pos h,if_neg (fun hh=>not_le.mpr h hh.2),zero_add]
      have ht (i : Fin k) : ¬(l i.succ=j ∧ a i.succ≤u) := fun e =>
        not_le.mpr (h.trans (((r102_labeled_valid_iff (fun i=>l i.succ) (fun i=>a i.succ)
          β (a 0)).mp ha.2.2).1 i).1) e.2
      simp [ht,spinAfter]
    · rw [if_neg h,ih _ _ _ ha.2.2]
      unfold r102TimedLabelHits
      by_cases e : l 0=j
      · rw [if_pos ⟨e,not_lt.mp h⟩,Micro.flip,if_pos e.symm,one_spinAfter_not,Nat.add_comm]
        rfl
      · rw [if_neg (fun hh=>e hh.1),Micro.flip,if_neg (Ne.symm e),zero_add]

theorem r102_labelHits_append {n p q : ℕ} (l : Fin p→Fin n) (r : Fin q→Fin n) (j : Fin n) :
    r102LabelHits (Fin.append l r) j=r102LabelHits l j+r102LabelHits r j := by
  simp only [r102LabelHits,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

/-- Each site's two jump-count parities must match across the closed
word. Merely asking that the total number of jumps be even is not used. -/
theorem r102_labeled_twoSlab_closure {n p q : ℕ} (x : Cube n)
    (l : Fin p→Fin n) (r : Fin q→Fin n) (a : Fin (p+q)→ℝ) :
    finish x (p+q) (r102LabeledTape (p+q) (Fin.append l r) a)=x ↔
      ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j) := by
  rw [r102_labeled_finish_iff_even]
  simp only [r102_labelHits_append,Nat.even_add]

/-- The retained boundary state is exactly the first slab's last state
on each coordinate. It is not independently reinitialized. -/
theorem r102_labeled_boundary_state {n p q : ℕ} {β τ : ℝ} (hτ : 0≤τ) (hτβ : τ≤β)
    (x : Cube n) (l : Fin p→Fin n) (r : Fin q→Fin n)
    (d : (Fin p→ℝ)×(Fin q→ℝ)) (hd : d.1∈strictAbsoluteCalendar p τ)
    (he : d.2∈strictAbsoluteCalendar q (β-τ)) :
    pathAt τ x (p+q) (r102LabeledTape (p+q) (Fin.append l r) (joinedPhysicalCutClock p q τ d)) =
      finish x p (r102LabeledTape p l d.1) := by
  have mem := (absoluteCalendarSlice_rectangle hτ hτβ d.1 (fun i=>d.2 i+τ)).mpr
    ⟨hd,by simpa only [add_sub_cancel_right] using he⟩
  have hv : valid β 0 (p+q)
      (r102LabeledTape (p+q) (Fin.append l r) (joinedPhysicalCutClock p q τ d)) :=
    (r102_labeled_valid_calendar _ _ β).mpr mem.1
  funext j
  rw [r102_labeled_pathAt_bit _ _ _ hv,r102_labeled_finish_bit]
  congr 1
  unfold r102TimedLabelHits r102LabelHits
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,joinedPhysicalCutClock_start,joinedPhysicalCutClock_tail]
  have a (i : Fin p) : d.1 i≤τ := (((strictAbsoluteCalendar_iff _ _ _).mp hd).1 i).2.le
  have b (i : Fin q) : ¬d.2 i+τ≤τ := by
    have h := (((strictAbsoluteCalendar_iff _ _ _).mp he).1 i).1
    linarith
  simp only [a,b,and_true,and_false,if_false,sum_const_zero,add_zero]

end SK

#print axioms SK.r102_labeled_tape_meas
#print axioms SK.r102_labeled_valid_calendar
#print axioms SK.r102_labeled_finish_bit
#print axioms SK.r102_labeled_pathAt_bit
#print axioms SK.r102_labeled_twoSlab_closure
#print axioms SK.r102_labeled_boundary_state

