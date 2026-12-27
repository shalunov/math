import GRClasses

/-! Row and column transport along equalities of actual Words. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

variable {n b d : ℕ} {a : Angle} {s : Pos}

abbrev RowOf (W : Words Bits n a s) := Fin (s.val * W.ratio.val)
abbrev ColOf (W : Words Bits n a s) := Fin (Twist.blocks n a.q * W.c.val)

variable {W V : Words Bits n a s} (e : W = V)

def rowMap : RowOf W ≃ RowOf V :=
  finCongr (congrArg (fun D => s.val * D.ratio.val) e)

def colMap : ColOf V ≃ ColOf W :=
  finCongr (congrArg (fun D => Twist.blocks n a.q * D.c.val) e.symm)

def carry (R : Roster (RowOf V) b d) : Roster (RowOf W) b d :=
  ⟨R.positive,(rowMap e).trans R.code⟩

theorem carry_level (R : Roster (RowOf V) b d) {t : ℕ} (h : t ≤ d)
    (x y : RowOf W) :
    (carry e R).project h x = (carry e R).project h y ↔
      R.project h (rowMap e x) = R.project h (rowMap e y) := by
  rw [Roster.project_eq,Roster.project_eq]
  rfl

theorem carry_letter (w : Word Bits (n+1)) (i : ColOf V) (x : RowOf W) :
    W.letters w (colMap e i,x) = V.letters w (i,rowMap e x) := by
  subst V
  rfl

theorem carry_inverse (R : Roster (RowOf V) b d) (w : Word Bits (n+1))
    (i : ColOf V) (x : Digits b d) :
    W.letters w (colMap e i,(carry e R).code.symm x) =
      V.letters w (i,R.code.symm x) := by
  subst V
  rfl

theorem carry_permutation (R : Roster (RowOf V) b d) (w : Word Bits (n+1))
    (i : ColOf V) (x : Digits b d) :
    rowLabel (s := s.val) (d := W.ratio.val)
      (W.instruction.perm w (colMap e i,(carry e R).code.symm x)) =
      V.letters w (i,R.code.symm x) :=
  (W.reads w _).trans (carry_inverse e R w i x)

end ToralAbC.Nested.Graded
