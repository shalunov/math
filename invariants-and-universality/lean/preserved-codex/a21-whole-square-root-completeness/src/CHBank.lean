import CHDistance

/-! Chronological cells inside the prescribed stripe, group and birth
windows. Each high digit occupies a distinct Feldman scale. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

structure Bank (n : ℕ) (a : Angle) (s : Pos) where
  F : Variable.Frame n a s

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

abbrev Out := Code (n+1) (B.F.u+1)
abbrev Ix := Fin (B.F.r+1)
abbrev Stripe := Fin (Twist.blocks n a.q)
abbrev XY := Fin s.val × Fin s.val
def strip := B.F.groups.val * (B.F.grid.N * (s.val*s.val))
def cells := Twist.blocks n a.q * B.strip
def ranks := ((B.F.r+1) * keys n) * B.cells
def L := span (radix n) B.ranks 1
abbrev Cell := Fin B.cells
abbrev Time := Fin B.L
abbrev Col := Fin (B.cells * B.L)

theorem npos : 0 < B.F.grid.N := by have := B.F.grid.gap; omega
theorem strip_pos : 0 < B.strip :=
  Nat.mul_pos B.F.groups.property (Nat.mul_pos B.npos (Nat.mul_pos s.property s.property))
theorem cells_pos : 0 < B.cells := Nat.mul_pos Stage.blocks_pos B.strip_pos
theorem cells_four : 4 ≤ B.cells := by
  have h : 4 ≤ Twist.blocks n a.q := by
    rw [Twist.blocks_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) a.pos)
  exact h.trans (Nat.le_mul_of_pos_right _ B.strip_pos)
theorem Lpos : 0 < B.L :=
  Nat.mul_pos (pow_pos (lt_of_lt_of_le (by decide) (big n)) _) (by decide)

def address : (Fin (Twist.blocks n a.q) × Fin B.F.groups.val × B.F.Block ×
    Fin s.val × Fin s.val) ≃ B.Cell :=
  (prodCongr (Equiv.refl _) ((prodCongr (Equiv.refl _)
    ((prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def block (c : B.Cell) := (B.address.symm c).2.2.1
def tupleAt (c : B.Cell) :=
  let z := B.address.symm c
  B.F.base z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def select (j : B.Out) (c : B.Cell) (i : B.Ix) := j (B.F.grid.visible (B.block c) i)
def flipAt (i : B.Ix) (x : Vec (n+1)) : ZMod 2 := if i.val < B.F.r then sign x else 0
def idAt (j : B.Out) (c : B.Cell) (i : B.Ix) : Fin B.ranks :=
  let x := B.select j c i
  Feldman.rank (finProdFinEquiv (i,key x)) (toggle (B.flipAt i x) c)
def axis (j : B.Out) (c : B.Cell) (i : B.Ix) (z : B.Time) : Fin (radix n) :=
  pattern (s:=radix n) (T:=1) (B.idAt j c i) (toggle (B.flipAt i (B.select j c i)) z)
def offset (j : B.Out) (c : B.Cell) (i : B.Ix) :=
  (split (prior n) (B.F.oldCode (B.tupleAt c) i)).1 + lo (B.select j c i)
def digit (j : B.Out) (c : B.Cell) (i : B.Ix) (z : B.Time) : Vec n :=
  (split (prior n)).symm (B.offset j c i,B.axis j c i z)
def atom (j : B.Out) (c : B.Cell) (z : B.Time) : Fin s.val :=
  B.F.oldCode.symm fun i => B.digit j c i z
def emit (j : B.Out) (p : B.Col) := B.atom j p.divNat p.modNat
def line (j : B.Out) := List.ofFn (B.emit j)

theorem line_length (j : B.Out) : (B.line j).length = B.cells * B.L := List.length_ofFn

theorem at_cell (j : B.Out) (c : B.Cell) (z : B.Time) :
    B.emit j (finProdFinEquiv (c,z)) = B.atom j c z := by
  change B.atom j (finProdFinEquiv.symm (finProdFinEquiv (c,z))).1
    (finProdFinEquiv.symm (finProdFinEquiv (c,z))).2 = _
  rw [symm_apply_apply]

theorem field (j : B.Out) (c : B.Cell) (z : B.Time) (i : B.Ix) :
    split (prior n) (B.F.oldCode (B.atom j c z) i) = (B.offset j c i,B.axis j c i z) := by
  rw [atom,apply_symm_apply,digit,apply_symm_apply]

end Bank

end ToralAbC.Nested.Channel
