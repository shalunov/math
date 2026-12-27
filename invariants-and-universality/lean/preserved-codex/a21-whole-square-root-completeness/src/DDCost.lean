import DDNearest

/-! Letter cost of a true tape interval. Costs add without a loss
over adjacent intervals, including the reversed copy runs. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (C : Code Letter) (x y : Tape Letter)
def cost (a : ℤ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, if errors C x y (a+(i:ℕ)) then (1:ℝ) else 0

theorem cost_nonneg (a : ℤ) (L : ℕ) : 0 ≤ cost C x y a L := by
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem cost_le (a : ℤ) (L : ℕ) : cost C x y a L ≤ L := by
  refine le_trans (b:=∑ _ ∈ Finset.range L, (1:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  split <;> norm_num

theorem cost_add (a : ℤ) (L R : ℕ) :
    cost C x y a (L+R) = cost C x y a L + cost C x y (a+L) R := by
  unfold cost
  rw [Finset.sum_range_add]
  simp only [Nat.cast_add,add_assoc]

theorem cost_shift (a : ℤ) (L b : ℕ) :
    cost C x y (a+b) L ≤ cost C x y a L + b := by
  have he := cost_add C x y a b L
  rw [add_comm b L,cost_add] at he
  linarith [cost_nonneg C x y a b,cost_le C x y (a+L) b]

theorem cost_parts (a : ℤ) (N q : ℕ) :
    cost C x y a (N*q) = ∑ i : Fin N, cost C x y (a+i.val*(q:ℤ)) q := by
  induction N with
  | zero => simp [cost]
  | succ N ih =>
    rw [Nat.succ_mul,cost_add,ih,Fin.sum_univ_castSucc]
    simp only [Nat.cast_mul,Fin.val_castSucc,Fin.val_last]

theorem wrong_cost (a : ℤ) (q i : ℕ) :
    ((wrong C x y (endAt a q i) q).card : ℝ) =
      cost C x y (a+i*(q:ℤ)) q := by
  unfold wrong cost
  rw [← Finset.sum_boole,← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  have he : endAt a q i - ((q-1-k:ℕ):ℤ) = a+i*(q:ℤ)+k := by unfold endAt; omega
  simp only [he]

theorem expense_eq (a : ℤ) (q N : ℕ) :
    expense C x y a q N = cost C x y a (N*q) := by
  rw [cost_parts]
  exact Finset.sum_congr rfl fun i _ => wrong_cost C x y a q i.val

end ToralAbC.Nested.Descent.Shift.Paired
