import CHStart

/-! Half-overlap exclusion with the literal floor convention. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem readable : Readable B.emit := by
  intro j k u m hu hend hm he
  have ht : 8 ≤ radix n := (by decide : 8 ≤ 4096).trans (big n)
  have hL := B.Lpos
  have h₁ : B.L ≤ m := by
    have hh := Nat.mul_le_mul_right B.L B.cells_four
    omega
  have eq (i : ℕ) (hi : i < B.L) : B.inspect j (u+i) = B.inspect k i := by
    have hx : u+i < B.cells * B.L := by omega
    have hy : i < B.cells * B.L := by omega
    rw [inspect,inspect,dite_eq_left hx,dite_eq_left hy,he i (hi.trans_le h₁) hx hy]
  let d : B.Cell := ⟨(u+B.L/2)/B.L,(Nat.div_lt_iff_lt_mul hL).mpr (by omega)⟩
  have ha := B.on_cell k B.beginCell
  rw [show B.beginCell.val = 0 from rfl,mul_zero] at ha
  have hlow : B.L*d.val ≤ u+B.L/2 := Nat.mul_div_le _ _
  have hhigh : u+B.L/2 < B.L*d.val+B.L := by
    have := Nat.div_add_mod (u+B.L/2) B.L
    have := Nat.mod_lt (u+B.L/2) hL
    unfold d
    dsimp only
    omega
  have hq := Slide.locate ht (by decide : 0 < 1) (B.on_cell j d) ha le_rfl
    (fun _ => rfl) hlow hhigh eq
  have hd : d = B.beginCell := B.term_detect hq
  rw [hd,show B.beginCell.val = 0 from rfl,mul_zero] at hhigh
  rw [hd] at hq
  have hb := B.on_cell j B.secondCell
  rw [show B.secondCell.val = 1 from rfl,mul_one] at hb
  exact Slide.cross ht (by decide : 0 < 1) ha hb
    (by rw [← hq]; exact B.rising j) hu (by change u < B.L; omega) eq

theorem physical_readable : Readable B.physical := by
  intro j k u m hu hend hm he
  rw [B.columns] at hend hm
  apply B.readable j k u m hu hend hm
  intro i hi hx hy
  have h := he i hi (hx.trans_eq B.columns.symm) (hy.trans_eq B.columns.symm)
  rw [B.ordered,B.ordered] at h
  exact h

theorem instruction_readable (past : List (Pos × Pos × Pos)) (w : Word Bits (n+1)) :
    Readable (fun j : B.F.New => fun z : Fin B.k =>
      rowLabel (k:=B.k) (s:=s.val) (d:=B.F.grid.ratio.val)
        ((B.entry past).instruction.perm w (z,j))) := by
  have he (j : B.F.New) (z : Fin B.k) :
      rowLabel (k:=B.k) (s:=s.val) (d:=B.F.grid.ratio.val)
        ((B.entry past).instruction.perm w (z,j)) =
        B.physical (B.F.newCode j) z := (B.entry past).reads w _
  simp only [he]
  exact fun j k => B.physical_readable (B.F.newCode j) (B.F.newCode k)

end Bank

end ToralAbC.Nested.Channel
