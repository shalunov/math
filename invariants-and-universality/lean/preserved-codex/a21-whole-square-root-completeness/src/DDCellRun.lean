import DDWindow

/-! A whole cell of the native book is a chronological list of
repeated words at constant stride. Its common origin includes the exact
front spacer. The label at each position is the literal old row. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable {x : Tape Letter} {a : ℤ} {n : ℕ}
variable (T : Trees) (e : Tolerances)

def cellWord (j : Row T (n+1)) (c : (DualGauge.actual T e n).Cell)
    (i : (DualGauge.actual T e n).Time) :=
  twisted T e n (older T e n j (finProdFinEquiv (c,i)))

def cellBase (a : ℤ) (m : Fin (DualGauge.angleAt T e n).q)
    (c : (DualGauge.actual T e n).Cell) :=
  let B := DualGauge.actual T e n
  a + ((m.val:ℤ)*B.k + c.val*B.L) * DualGauge.copies T e n * (DualGauge.angleAt T e n).q

theorem cell_run {j : Row T (n+1)} (hx : occurs x a (twisted T e (n+1) j))
    (m : Fin (DualGauge.angleAt T e n).q) (c : (DualGauge.actual T e n).Cell) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ (DualGauge.angleAt T e n).q ∧
      runAt x (cellBase T e a m c + b) (DualGauge.angleAt T e n).q
        (DualGauge.copies T e n) (cellWord T e j c) := by
  let B := DualGauge.actual T e n
  let θ := DualGauge.angleAt T e n
  obtain ⟨⟨d,v⟩,rfl⟩ := (finProdFinEquiv (m:=Twist.blocks n θ.q) (n:=B.strip)).surjective c
  have hb := front_bounds n θ m.val d.val
  refine ⟨_,hb.1,hb.2,?_⟩
  intro i
  rw [expansion] at hx
  let F := blocksAt T e n j
  have he := physical_occurs (at_least_two T e n) F.len hx m d (finProdFinEquiv (v,i))
  have hr : F.w (finProdFinEquiv (d,finProdFinEquiv (v,i))) =
      cellWord T e j (finProdFinEquiv (d,v)) i := by
    change twisted T e n (older T e n j
      (finCongr B.columns (finProdFinEquiv (d,finProdFinEquiv (v,i))))) = _
    erw [pack_three d v i]
    rfl
  rw [hr] at he
  convert he using 1
  unfold cellBase
  simp only [finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]
  simp only [Channel.Bank.c,Nat.cast_mul]
  dsimp only [B,θ,DualGauge.angleAt]
  ring

end ToralAbC.Nested.Descent.Shift.Paired
