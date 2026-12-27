import DDPathLimit
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

def loss (P : ℤ → Prop) (a : ℤ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, if P (a+i) then (1:ℝ) else 0

variable (P : ℤ → Prop) (a : ℤ) (L : ℕ)

theorem loss_nonneg : 0 ≤ loss P a L :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem loss_le : loss P a L ≤ L := by
  refine le_trans (b:=∑ _ ∈ Finset.range L, (1:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  split <;> norm_num

theorem loss_add (R : ℕ) : loss P a (L+R) = loss P a L + loss P (a+L) R := by
  unfold loss
  rw [Finset.sum_range_add]
  simp only [Nat.cast_add,add_assoc]

theorem loss_parts (q : ℕ) :
    loss P a (L*q) = ∑ i : Fin L, loss P (a+i.val*(q:ℤ)) q := by
  induction L with
  | zero => simp [loss]
  | succ N ih =>
    rw [Nat.succ_mul,loss_add,ih,Fin.sum_univ_castSucc]
    simp only [Nat.cast_mul,Fin.val_castSucc,Fin.val_last]

theorem loss_mono {Q : ℤ → Prop} (h : ∀ p, a ≤ p → p < a+L → P p → Q p) :
    loss P a L ≤ loss Q a L := by
  refine Finset.sum_le_sum fun i hi => ?_
  have := Finset.mem_range.mp hi
  specialize h (a+i) (by omega) (by omega)
  split_ifs <;> first | norm_num; done | tauto

theorem loss_bound {q : ℕ} {c : ℝ}
    (h : ∀ i : Fin L, loss P (a+i.val*(q:ℤ)) q ≤ c) :
    loss P a (L*q) ≤ L*c := by
  rw [loss_parts]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem loss_guard {Q : ℤ → Prop} (m : ℕ)
    (h : ∀ p, a+m ≤ p → p < a+L-m → P p → Q p) :
    loss P a L ≤ loss Q a L + 2*m := by
  by_cases hl : 2*m ≤ L
  · let k := L-m-m
    have hL : L = m+k+m := by unfold k; omega
    have hx : loss P (a+m) k ≤ loss Q (a+m) k :=
      loss_mono _ _ _ fun p hp hp' => h p hp (by unfold k at hp'; omega)
    rw [hL,loss_add,loss_add P,loss_add Q,loss_add Q]
    linarith [loss_nonneg Q a m, loss_nonneg Q (a+↑(m+k)) m,loss_le P a m,
      loss_le P (a+↑(m+k)) m]
  have hb : (L:ℝ) ≤ 2*m := by exact_mod_cast le_of_not_ge hl
  linarith [loss_le P a L,loss_nonneg Q a L]

theorem loss_slide (b : ℕ) : loss P a L ≤ loss P (a+b) L + b := by
  have h := loss_add P a L b
  rw [add_comm L b,loss_add] at h
  linarith [loss_le P a b,loss_nonneg P (a+L) b]

end ToralAbC.Nested.Descent.Shift.Paired
