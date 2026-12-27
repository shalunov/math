import ADPhysical

/-! A whole cell of the native book is a chronological list of
repeated words at constant stride. Its common origin includes the exact
front spacer. The label at each position is the literal old row. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {x : Tape Letter} {a : ℤ} {n : ℕ}
def runAt {N : ℕ} (x : Tape Letter) (u : ℤ) (q l : ℕ) (w : Fin N → List Letter) :=
  ∀ i, occurs x (u + i.val*(l:ℤ)*q) (repeatWord (l-1) (w i))

variable (T : Trees) (e : Tolerances)

def cellWord (j : Row T (n+1)) (c : (TraceGauge.actual T e n).Cell)
    (i : (TraceGauge.actual T e n).Time) :=
  twisted T e n (older T e n j (finProdFinEquiv (c,i)))

def cellBase (a : ℤ) (m : Fin (TraceGauge.angleAt T e n).q)
    (c : (TraceGauge.actual T e n).Cell) :=
  let B := TraceGauge.actual T e n
  a + ((m.val:ℤ)*B.k + c.val*B.L) * TraceGauge.copies T e n * (TraceGauge.angleAt T e n).q

theorem cell_run {j : Row T (n+1)} (hx : occurs x a (twisted T e (n+1) j))
    (m : Fin (TraceGauge.angleAt T e n).q) (c : (TraceGauge.actual T e n).Cell) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ (TraceGauge.angleAt T e n).q ∧
      runAt x (cellBase T e a m c + b) (TraceGauge.angleAt T e n).q
        (TraceGauge.copies T e n) (cellWord T e j c) := by
  let B := TraceGauge.actual T e n
  let θ := TraceGauge.angleAt T e n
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
  dsimp only [B,θ,TraceGauge.angleAt]
  ring

end ToralAbC.Nested.Descent.Shift
