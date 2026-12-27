import DAAnchor

/-! Each side uses its own push and its own flip. The equality test in
Expansion.translate_cells is obtained from cell_iff, Refinement.full,
order_cell and order_pattern. It concerns two positions on one side. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

open Branch Decoration
variable (e : Tolerances)

abbrev N := Expansion.count (shape 0) (D e) (K e)
abbrev t := (shape 0).scale
abbrev L := span 8 (K e * N e) t

theorem actual_L : L e = Expansion.L (shape 0) (D e) (K e) :=
  Expansion.period_eq (shape 0) (D := D e) (K := K e)

theorem full_size : N e * L e = Rule.length e 0 :=
  (Expansion.total_eq (shape 0) (D := D e) (K := K e)).trans (slot_count e).symm

theorem length_formula : (angle e 1).q = N e * L e * ell e 0 := by
  rw [q_one, full_size, width_eq]

def side (j : Row e 1) := flip (decoded e j).1

def read (w : Word Bits 1) (j : Row e 1) :=
  Expansion.lookup (Expansion.translate (shape 0) (D := D e) (seed e w j)
    (side e j) (push (decoded e j).1))

theorem read_cells (w : Word Bits 1) (j : Row e 1) :
    Cells 8 t (seed e w j) (side e j) (read e w j) (N e) :=
  Expansion.translate_cells (shape 0) _ _ _

theorem read_at (w : Word Bits 1) (j : Row e 1) (i : Position e 0) :
    read e w j i.val =
      some ((finCongr (realized 0 e)).symm (old e 0 w j i)) := by
  rw [old_eq, Equiv.symm_apply_apply]
  have hi := i.isLt.trans_eq (slot_count e)
  unfold read Expansion.lookup
  rw [dite_eq_left hi]
  rfl

theorem surviving (w v : Word Bits 1) (j k : Row e 1) {x y : ℕ}
    (hx : x < (angle e 1).q) (hy : y < (angle e 1).q)
    (nx : x % ell e 0 ≠ 0) (ny : y % ell e 0 ≠ 0)
    (he : (name e true 1 w j)[x]? = (name e true 1 v k)[y]?) :
    read e w j (x / ell e 0) = read e v k (y / ell e 0) := by
  rw [length_formula, full_size] at hx hy
  rw [literal, literal, chunk_at (symbol e w j) (ell_pos e) x hx nx,
      chunk_at (symbol e v k) (ell_pos e) y hy ny] at he
  let i : Position e 0 := ⟨x / ell e 0, (Nat.div_lt_iff_lt_mul (ell_pos e)).mpr hx⟩
  let i' : Position e 0 := ⟨y / ell e 0, (Nat.div_lt_iff_lt_mul (ell_pos e)).mpr hy⟩
  have hl : symbol e w j i = symbol e v k i' := Option.some.inj he
  unfold symbol at hl
  have hh : old e 0 w j i = old e 0 v k i' := Sum.inl.inj hl
  change read e w j i.val = read e v k i'.val
  rw [read_at, read_at, hh]
end ToralAbC.Symbolic.DepthOne.Fine
