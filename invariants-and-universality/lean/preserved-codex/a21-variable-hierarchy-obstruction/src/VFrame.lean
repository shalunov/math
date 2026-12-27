import VAction

/-! A transition at the actual phase height. The inherited column geometry
is reused with a full radix of code slots and a new additive letter rule. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

structure Frame (n : ℕ) (a : Angle) (s : Pos) where
  r : ℕ
  u : ℕ
  step : u = r ∨ u = r+1
  oldEq : s.val = Scale.rows n r
  groups : Pos

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

def grid : Stage n a s :=
  { scheduled a s F.oldEq F.step F.groups with
    L := total n
    digit := digitCode (Nat.le_trans Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (size_ge n) (slotsN n))) }

abbrev New := F.grid.Row
abbrev Col := Fin F.grid.k
abbrev Block := F.grid.Block

def oldCode : Fin s.val ≃ Code n (F.r+1) := F.grid.old.code.trans (vecCode n _)
def newCode : F.New ≃ Code (n+1) (F.u+1) := F.grid.nextRows.code.trans (vecCode (n+1) _)

theorem output : s.val * F.grid.ratio.val = Scale.rows (n+1) F.u := F.grid.newEq

def slot (v : F.Block) (l : Fin (slotsN n)) := if v.val % 2 = 0 then l else l.rev

def base (d : Fin (Twist.blocks n a.q)) (v : F.Block) (x y : Fin s.val) :=
  if v.val % 2 = 0 then (if d.val % 2 = 0 then x else y)
  else (if d.val % 2 = 0 then y.rev else x.rev)

def delta (j : F.New) (v : F.Block) (l : Fin (slotsN n)) : Code n (F.r+1) :=
  fun i => encodeSlot (F.slot v l) (F.newCode j (F.grid.visible v i))

def perm (j : F.New) (v : F.Block) (l : Fin (slotsN n)) : Perm (Fin s.val) :=
  (F.oldCode.trans (Equiv.addRight (F.delta j v l))).trans F.oldCode.symm

def whereAt (d : Fin (Twist.blocks n a.q)) (g : Fin F.groups.val)
    (v : F.Block) (l : Fin (slotsN n)) (x y : Fin s.val) : F.Col :=
  F.grid.place (finProdFinEquiv (d,g)) v l x y

def raw (j : F.New) (z : F.grid.Address) : Fin s.val :=
  F.perm j z.2.1 z.2.2.1 (F.base (finProdFinEquiv.symm
    (show Fin (Twist.blocks n a.q * F.groups.val) from z.1)).1 z.2.1 z.2.2.2.1 z.2.2.2.2)

def read (j : F.New) (i : F.Col) := F.raw j (F.grid.pack.symm i)

theorem read_at (j : F.New) (d : Fin (Twist.blocks n a.q)) (g : Fin F.groups.val)
    (v : F.Block) (l : Fin (slotsN n)) (x y : Fin s.val) :
    F.read j (F.whereAt d g v l x y) = F.perm j v l (F.base d v x y) := by
  erw [read,whereAt,F.grid.decode_place]
  unfold raw; erw [symm_apply_apply]

theorem read_code (j : F.New) (d : Fin (Twist.blocks n a.q)) (g : Fin F.groups.val)
    (v : F.Block) (l : Fin (slotsN n)) (x y : Fin s.val) (i : Fin (F.r+1)) :
    F.oldCode (F.read j (F.whereAt d g v l x y)) i =
      F.oldCode (F.base d v x y) i +
        encodeSlot (F.slot v l) (F.newCode j (F.grid.visible v i)) := by
  rw [F.read_at,perm,trans_apply,apply_symm_apply]
  rfl

theorem exhaust (z : F.Col) : ∃ d g v l x y, z = F.whereAt d g v l x y := by
  obtain ⟨j,v,l,x,y,rfl⟩ := F.grid.exhaust z
  obtain ⟨⟨d,g⟩,rfl⟩ := (finProdFinEquiv (m := Twist.blocks n a.q) (n := F.groups.val)).surjective j
  exact ⟨d,g,v,l,x,y,rfl⟩

end Frame

end ToralAbC.Nested.Variable
