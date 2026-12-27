import VFrame

/-! Uniform multiplicities on the native Slots. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

theorem base_flat (d : Fin (Twist.blocks n a.q)) (v : F.Block) :
    Flat (fun z : Fin s.val × Fin s.val => F.base d v z.1 z.2) := by
  have hx := (Refinement.flat_perm (Equiv.refl (Fin s.val))).drop (Fin s.val)
  have hy := hx.reindex (Equiv.prodComm _ _)
  unfold base
  by_cases hv : v.val % 2 = 0 <;> by_cases hd : d.val % 2 = 0 <;>
    simp only [hv,hd,ite_true,ite_false]
  · exact hx
  · exact hy
  · exact hy.rename Fin.revPerm
  · exact hx.rename Fin.revPerm

def oneSlot (j : F.New) (d : Fin (Twist.blocks n a.q)) (v : F.Block) (l : F.grid.Slot)
    (z : Fin s.val × Fin s.val) := F.perm j v l (F.base d v z.1 z.2)

theorem slot_flat (j : F.New) (d : Fin (Twist.blocks n a.q)) (v : F.Block) (l : F.grid.Slot) :
    Flat (F.oneSlot j d v l) := (F.base_flat d v).rename (F.perm j v l)

def oneBlock (j : F.New) (d : Fin (Twist.blocks n a.q)) (v : F.Block)
    (z : F.grid.Tail) := F.oneSlot j d v z.1 z.2

theorem block_flat (j : F.New) (d : Fin (Twist.blocks n a.q)) (v : F.Block) :
    Flat (F.oneBlock j d v) := flat_rows (f := F.oneSlot j d v) (F.slot_flat j d v)

def oneGroup (j : F.New) (g : Fin F.grid.J) (z : F.Block × F.grid.Tail) :=
  F.oneBlock j (finProdFinEquiv.symm
    (show Fin (Twist.blocks n a.q * F.groups.val) from g)).1 z.1 z.2

theorem group_flat (j : F.New) (g : Fin F.grid.J) :
    Flat (F.oneGroup j g) :=
  flat_rows (f := F.oneBlock j (finProdFinEquiv.symm
    (show Fin (Twist.blocks n a.q * F.groups.val) from g)).1) (F.block_flat j _)

theorem raw_flat (j : F.New) : Flat (F.raw j) :=
  flat_rows (f := F.oneGroup j) (F.group_flat j)

def floorEll (n : ℕ) (past : List (Pos × Pos × Pos)) :=
  max (4*Scale.R (n+2)^2) (9*(Rows.prevEll past)^2) + 2

def words (past : List (Pos × Pos × Pos)) : Words Bits n a s where
  c := F.grid.c
  mult := F.grid.mult
  ratio := F.grid.ratio
  even := F.grid.even
  lower := floorEll n past
  divisor := ⟨1,by decide⟩
  letters _ z := F.read z.2 z.1
  uniform _ := by
    intro j x
    have h := ((F.raw_flat j).reindex F.grid.pack.symm) x
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact Nat.eq_div_of_mul_eq_left s.property.ne' h

theorem reads (past : List (Pos × Pos × Pos)) (w : Word Bits (n+1)) (i : F.Col) (j : F.New) :
    rowLabel (k := F.grid.k) (s := s.val) (d := F.grid.ratio.val)
      ((F.words past).instruction.perm w (i,j)) = F.read j i :=
  (F.words past).reads w (i,j)

end Frame

end ToralAbC.Nested.Variable
