import GRRows

/-! The roster equivalences commute with the letters, then with the
actual old-letter substitution, for the given past and tree. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan Symbolic History Window
variable (P : Plan)

def firstSlot (i : Fin P.firstLength) :=
  i.cast (mul_assoc P.first.D P.first.U (width P.p₀ P.first.L))

def firstLetter (w : Word Bits 1) (x : FirstRow P) (i : Fin P.firstLength) :=
  P.entry₀.letters w (firstSlot P i,x)

theorem first_read (w : Word Bits 1) (x : Digits P.A 2) (i : Fin P.firstLength) :
    firstLetter P w ((firstRoster P).code.symm x) i = P.origin ((twoDigits P).symm x) i :=
  P.reads₀ w ((twoDigits P).symm x) i

theorem first_at (w : Word Bits 1) (x : FirstRow P) (i : Fin P.firstLength) :
    firstLetter P w x i = P.origin (firstDecode P x) i := by
  have h := P.reads₀ w (firstDecode P x) i
  have hx : P.firstRow (firstDecode P x) = x := (firstDecode P).symm_apply_apply x
  rw [hx] at h
  exact h

variable (a : Angle) (s : Pos) (hs : s.val = P.oldRows)
    (past : List (Pos × Pos × Pos)) (T : Trees)

def nextSlot (i : (P.S a).pos P.p₁) :=
  i.cast (mul_assoc (P.S a).D (P.S a).U (width P.p₁ (P.S a).L))

theorem next_read (x : Digits P.B 3) (i : Fin ((P.S a).D * P.cols a)) :
    (P.entry₁ a s hs past).letters (cut (bits (control T)) 2)
      (i,(nextRoster P s hs).code.symm x) =
    P.oldEquiv s hs (P.source a (birthBit T) ((threeDigits P).symm x) i) :=
  P.reads₁ a s hs past T ((threeDigits P).symm x) i

def inner (x : NextRow P s) (i : (P.S a).pos P.p₁) :=
  (P.oldEquiv s hs).symm ((P.entry₁ a s hs past).letters (cut (bits (control T)) 2)
    (nextSlot P a i,x))

theorem inner_at (x : NextRow P s) (i : (P.S a).pos P.p₁) :
    inner P a s hs past T x i =
      (P.S a).common (P.shape_ok 1 a) P.p₁ (birthBit T) (P.nextEquiv s hs x) i := by
  have h := P.decode_step a s hs past T (P.nextEquiv s hs x) i
  unfold Plan.decoded at h
  rw [symm_apply_apply] at h
  exact h

def joined (x : NextRow P s) (i : (P.S a).pos P.p₁) (j : Fin P.firstLength) :=
  firstLetter P (cut (bits (control T)) 1) (P.firstRow (inner P a s hs past T x i)) j

theorem joined_at (x : NextRow P s) (i : (P.S a).pos P.p₁) (j : Fin P.firstLength) :
    joined P a s hs past T x i j =
      (P.S a).odometer P.U₀ (P.shape_ok 1 a) P.p₀ P.p₁ (birthBit T)
        (P.nextEquiv s hs x) (finProdFinEquiv (i,j)) := by
  have h := P.read_word a s hs past T (P.nextEquiv s hs x) i j
  unfold Plan.decoded at h
  rw [symm_apply_apply] at h
  exact h

theorem joined_digits (x : Digits P.B 3) (i : (P.S a).pos P.p₁) (j : Fin P.firstLength) :
    joined P a s hs past T ((nextRoster P s hs).code.symm x) i j =
      (P.S a).odometer P.U₀ (P.shape_ok 1 a) P.p₀ P.p₁ (birthBit T)
        ((threeDigits P).symm x) (finProdFinEquiv (i,j)) := by
  rw [joined_at,next_inverse,apply_symm_apply]

end ToralAbC.Nested.Graded
