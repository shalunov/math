import DDExceptions

/-! For any source cell of low enough error other than the two possible
diagonal exceptions, find the target cell and obtain every required
score from the actual displaced occurrences. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ} {x y : Tape Letter} {a b : ℤ}

def cover (a b : ℤ) (Q : ℕ) := (Q:ℤ) ≤ 1-a-b ∧ 1-a-b < 2*(Q:ℤ)
def center (n : ℕ) (a b : ℤ) := nearest (1-a-b) (period T e n) - 1

def cellCost (C : Code Letter) (x y : Tape Letter) (a : ℤ)
    (m : Fin (widthAt T e n)) (c : Fin (number T e n)) :=
  cost C x y (a+idx m c*period T e n) (period T e n)

theorem cell_bounds (hc : cover a b (widthAt T e (n+1)))
    (m : Fin (widthAt T e n)) (c : Fin (number T e n)) :
    0 ≤ center T e n a b - idx m c ∧ center T e n a b - idx m c < 2*(total T e n:ℤ) := by
  rw [total_shape] at hc
  unfold cover at hc
  rw [Nat.cast_mul,← mul_assoc] at hc
  have hp : 0 < (period T e n:ℤ) := by exact_mod_cast period_pos T e n
  have := nearest_range hp hc.1 hc.2
  have hd : 0 ≤ idx m c ∧ idx m c < total T e n := idx_range m c
  unfold center
  omega

set_option maxHeartbeats 1600000 in
theorem cheap_cell {δ : ℝ} {C : Code Letter}
    (hd : 0 < δ) (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n)
    (hs : short C (widthAt T e n)) (j k : Row T (n+1))
    (hx : occurs x a (twisted T e (n+1) j)) (hy : doubled y b (twisted T e (n+1) k))
    (hc : cover a b (widthAt T e (n+1))) (m : Fin (widthAt T e n)) (c : Fin (number T e n))
    (hne : c ∉ diagonal (number T e n) (center T e n a b))
    (hl : 24 ≤ (ticksAt T e n:ℝ)*δ)
    (he : cellCost T e C x y a m c ≤ (period T e n:ℝ)*δ/24) :
    Dual.compared T (DualGauge.actual T e n) (t:=t) h (code T (n+1) j) (code T (n+1) k) c := by
  let J := center T e n a b
  let r := J-idx m c
  obtain ⟨h₁,h₂⟩ := cell_bounds T e hc m c
  obtain ⟨d,w,f,hdw,hf,hf',hy'⟩ := target_run T e hy h₁ h₂
  obtain ⟨g,hg,hg',hx'⟩ := cell_run T e hx m c
  rw [base_eq] at hx'
  refine ⟨d,?_,?_⟩
  · intro eq
    subst d
    apply hne (diagonal_mem c (m.val+w) J ?_)
    change J-idx m c = _ at hdw
    unfold idx at hdw
    rw [add_mul]
    omega
  have ho : idx m c + r + 1 = nearest (1-a-b) (ticksAt T e n*(widthAt T e n:ℤ)) := by
    unfold r J center period
    rw [Nat.cast_mul]
    ring
  have hp := nearest_pivot (ticks_pos T e n) (DualGauge.angleAt T e n).pos
    (a:=a) (b:=b) (i:=idx m c) (j:=r) (d:=g) (d':=f)
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hg'⟩ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hf'⟩ ho
  intro i
  apply cell_score T e hd hu hn h hs j k c d hx' hy' _ _ i
  · unfold substantial period
    rw [Nat.cast_mul]
    exact hp
  rw [expense_eq]
  have hm := cost_shift C x y (a+idx m c*period T e n) (period T e n) g
  change 12*cost C x y _ (period T e n) ≤ _
  unfold cellCost at he
  have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (widthAt T e n))
  have hs' : (g:ℝ) ≤ widthAt T e n := by exact_mod_cast hg'
  have heq : (period T e n:ℝ) = (ticksAt T e n:ℝ)*widthAt T e n := Nat.cast_mul _ _
  rw [heq] at he
  linarith only [he,hm,hh,hs']

end ToralAbC.Nested.Descent.Shift.Paired
