import CHWords

/-! E3 synchronization uses only the terminal high digit. No involution
acts on that old terminal coordinate. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

abbrev lastIx : B.Ix := Fin.last B.F.r
def terminal (j : B.Out) (c : B.Cell) := B.idAt j c B.lastIx
def inspect (j : B.Out) (p : ℕ) :=
  if h : p < B.cells * B.L then B.topAt B.lastIx (B.emit j ⟨p,h⟩) else 0

theorem sign_last (x : Vec (n+1)) : B.flipAt B.lastIx x = 0 := ite_eq_right (lt_irrefl _)

theorem term_formula (j : B.Out) (c : B.Cell) :
    B.terminal j c = Feldman.rank
      (finProdFinEquiv (B.lastIx,key (B.select j c B.lastIx))) c := by
  rw [terminal,idAt]
  simp only [B.sign_last,toggle_zero]
  rfl

theorem term_detect {j k : B.Out} {c d : B.Cell} (he : B.terminal j c = B.terminal k d) :
    c = d := by
  rw [B.term_formula,B.term_formula] at he
  exact (rank_inj he).2

theorem on_cell (j : B.Out) (c : B.Cell) :
    Slide.At (radix n) 1 (B.terminal j c) (B.inspect j) (B.L*c.val) := by
  intro i hi
  let z : B.Time := ⟨i,hi⟩
  have he : (finProdFinEquiv (c,z)).val = B.L*c.val+i := by
    rw [finProdFinEquiv_apply_val,add_comm]
  rw [← he,inspect,dite_eq_left (finProdFinEquiv (c,z)).isLt,Fin.eta,B.at_cell,
      topAt,B.field]
  change (B.axis j c B.lastIx z).val = _
  erw [axis,B.sign_last,toggle_zero,formula]
  rfl

def beginCell : B.Cell := ⟨0,B.cells_pos⟩
def secondCell : B.Cell := ⟨1,lt_of_lt_of_le (by decide) B.cells_four⟩

include B in
theorem wide : 2 ≤ s.val := by
  rw [B.F.oldEq,Scale.rows]
  exact (size_ge n).trans (Nat.le_self_pow (Nat.succ_ne_zero _ ) _)

theorem start_blocks : B.block B.beginCell = B.block B.secondCell := by
  let d : Fin (Twist.blocks n a.q) := ⟨0,Stage.blocks_pos⟩
  let g : Fin B.F.groups.val := ⟨0,B.F.groups.property⟩
  let x : Fin s.val := ⟨0,s.property⟩
  let y : Fin s.val := ⟨1,B.wide⟩
  have h₀ : B.beginCell = B.cell d g B.F.grid.firstBlock (x,x) := by
    apply Fin.ext
    change 0 = (finProdFinEquiv (d,finProdFinEquiv (g,
      finProdFinEquiv (B.F.grid.firstBlock,finProdFinEquiv (x,x))))).val
    simp [finProdFinEquiv_apply_val,d,g,Stage.firstBlock,x]
  have h₁ : B.secondCell = B.cell d g B.F.grid.firstBlock (x,y) := by
    apply Fin.ext
    change 1 = (finProdFinEquiv (d,finProdFinEquiv (g,
      finProdFinEquiv (B.F.grid.firstBlock,finProdFinEquiv (x,y))))).val
    simp [finProdFinEquiv_apply_val,d,g,Stage.firstBlock,x,y]
  rw [h₀,h₁,B.cell_block,B.cell_block]

theorem rising (j : B.Out) :
    (B.terminal j B.beginCell).val < (B.terminal j B.secondCell).val := by
  rw [B.term_formula,B.term_formula,select,select,B.start_blocks]
  simp only [Feldman.rank,finProdFinEquiv_apply_val,beginCell,secondCell]
  omega

end Bank

end ToralAbC.Nested.Channel
