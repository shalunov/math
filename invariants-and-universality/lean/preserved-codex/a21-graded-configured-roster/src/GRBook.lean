import GRTransport

/-! The two rosters on the actual path of any of the configured books. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan Symbolic History Window
variable (P : Plan) (B : Book Bits) (e : Tolerances)

abbrev W₀ := (P.book B).entry e 0
abbrev W₁ := (P.book B).entry e 1
abbrev phaseOne := P.frame B e 1
abbrev inherited := nextRoster P (phaseOne P B e).s (P.first_height B e)

def stageZero : Roster (RowOf (W₀ P B e)) P.A 2 :=
  carry (P.first_entry B e) (firstRoster P)

def stageOne : Roster (RowOf (W₁ P B e)) P.B 3 :=
  carry (P.second_entry B e) (inherited P B e)

theorem path_counts : (stageZero P B e).Counts ∧ (stageOne P B e).Counts :=
  ⟨(stageZero P B e).counts,(stageOne P B e).counts⟩

theorem book_first (w : Word Bits 1) (x : Digits P.A 2) (j : Fin P.firstLength) :
    (W₀ P B e).letters w (colMap (P.first_entry B e) (firstSlot P j),
      (stageZero P B e).code.symm x) = P.origin ((twoDigits P).symm x) j :=
  (carry_inverse (P.first_entry B e) (firstRoster P) w (firstSlot P j) x).trans
    (first_read P w x j)

variable (T : Trees)

theorem book_next (x : Digits P.B 3) (i : ColOf (P.entry₁ (phaseOne P B e).a
    (phaseOne P B e).s (P.first_height B e) (phaseOne P B e).past)) :
    (W₁ P B e).letters (cut (bits (control T)) 2)
      (colMap (P.second_entry B e) i,(stageOne P B e).code.symm x) =
      P.oldEquiv (phaseOne P B e).s (P.first_height B e)
        (P.source (phaseOne P B e).a (birthBit T) ((threeDigits P).symm x) i) :=
  (carry_inverse (P.second_entry B e) (inherited P B e) _ i x).trans
    (next_read P _ _ (P.first_height B e) _ T x i)

abbrev Outer := (P.S (phaseOne P B e).a).pos P.p₁

def pathInner (x : RowOf (W₁ P B e)) (i : Outer P B e) :=
  (P.oldEquiv (phaseOne P B e).s (P.first_height B e)).symm
    ((W₁ P B e).letters (cut (bits (control T)) 2)
      (colMap (P.second_entry B e) (nextSlot P (phaseOne P B e).a i),x))

def pathFirst (w : Word Bits 1) (x : RowOf (W₀ P B e)) (j : Fin P.firstLength) :=
  (W₀ P B e).letters w (colMap (P.first_entry B e) (firstSlot P j),x)

def pathWord (x : RowOf (W₁ P B e)) (i : Outer P B e) (j : Fin P.firstLength) :=
  pathFirst P B e (cut (bits (control T)) 1)
    ((rowMap (P.first_entry B e)).symm (P.firstRow (pathInner P B e T x i))) j

theorem path_first_at (w : Word Bits 1) (x : RowOf (W₀ P B e)) (j : Fin P.firstLength) :
    pathFirst P B e w x j = firstLetter P w (rowMap (P.first_entry B e) x) j :=
  carry_letter (P.first_entry B e) w _ x

theorem path_word_at (x : RowOf (W₁ P B e)) (i : Outer P B e) (j : Fin P.firstLength) :
    pathWord P B e T x i j =
      joined P (phaseOne P B e).a (phaseOne P B e).s (P.first_height B e)
        (phaseOne P B e).past T (rowMap (P.second_entry B e) x) i j := by
  rw [pathWord,path_first_at]
  erw [(rowMap (P.first_entry B e)).apply_symm_apply,pathInner]
  erw [carry_letter (P.second_entry B e)]
  rfl

theorem path_odometer (x : Digits P.B 3) (i : Outer P B e) (j : Fin P.firstLength) :
    pathWord P B e T ((stageOne P B e).code.symm x) i j =
      (P.S (phaseOne P B e).a).odometer P.U₀ (P.shape_ok 1 (phaseOne P B e).a)
        P.p₀ P.p₁ (birthBit T) ((threeDigits P).symm x) (finProdFinEquiv (i,j)) := by
  rw [path_word_at]
  have h : rowMap (P.second_entry B e) ((stageOne P B e).code.symm x) =
      (inherited P B e).code.symm x :=
    (rowMap (P.second_entry B e)).apply_symm_apply _
  rw [h]
  exact joined_digits P _ _ (P.first_height B e) _ T x i j

end ToralAbC.Nested.Graded
