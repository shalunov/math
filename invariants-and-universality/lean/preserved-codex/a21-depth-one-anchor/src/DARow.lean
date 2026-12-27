import DAFlip

/-! Realized row and slot casts, followed by cancellation of the common
cube action on actual old letters. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

open Rule Expansion Branch
variable (e : Tolerances)

abbrev D := stripes e 0
abbrev K := Rows.count 0 (height e 0)
abbrev period := Expansion.B (shape 0) (D e) (K e)
abbrev copiesPer := Expansion.W (shape 0) (D e) (K e)
abbrev coarseSize := D e * period e
abbrev scale := copiesPer e * ell e 0

theorem column_count : columns e 0 = width (shape 0) (D e) (K e) := by
  exact congrArg (fun F => F.c.val) (realized_rule 0 e)

theorem slot_count : Rule.length e 0 = D e * width (shape 0) (D e) (K e) :=
  congrArg (D e * ·) (column_count e)

theorem side_count : Rule.length e 0 = coarseSize e * copiesPer e := by
  rw [slot_count]
  exact (Nat.mul_assoc _ _ _).symm

theorem q_one : (angle e 1).q = coarseSize e * scale e := by
  rw [denom e 0, show (angle e 0).q = 1 from rfl, Nat.mul_one, Nat.mul_one, side_count]
  exact Nat.mul_assoc _ _ _

theorem ell_large : 11 ≤ ell e 0 := ell_bound 0 e

def linked (j : Row e 1) : Fin (height e 0 * 2) :=
  finCongr ((height_next 0 e).trans (congrArg (height e 0 * ·) (two 0 e))) j

def decoded (j : Row e 1) :=
  Saturation.code (s := (phase e 0).s) (realized 0 e) (linked e j)

def seed (w : Word Bits 1) (j : Row e 1) : Fin (K e) :=
  Saturation.anchor (s := (phase e 0).s) (realized 0 e) w (decoded e j).1 (decoded e j).2

def slotAt (i : Position e 0) : Fin (D e * width (shape 0) (D e) (K e)) :=
  finCongr (slot_count e) i

theorem transport {n : ℕ} {a : Angle} {s : Pos} {F G : Words Bits n a s}
    (h : F = G) (w : Word Bits (n+1))
    (i : Fin (Twist.blocks n a.q * F.c.val)) (j : Fin (s.val * F.ratio.val))
    (i' : Fin (Twist.blocks n a.q * G.c.val)) (j' : Fin (s.val * G.ratio.val))
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    F.letters w (i,j) = G.letters w (i',j') := by
  subst G
  rw [Fin.ext hi, Fin.ext hj]

theorem old_eq (w : Word Bits 1) (j : Row e 1) (i : Position e 0) :
    old e 0 w j i = finCongr (realized 0 e)
      (push (decoded e j).1 (row (shape 0) (seed e w j)
        (order (flip (decoded e j).1) (slotAt e i)))) := by
  exact transport (realized_rule 0 e) w i (finCongr (height_next 0 e) j)
    (slotAt e i) (linked e j) rfl rfl

theorem pair_raw {w v : Word Bits 1} {j k : Row e 1}
    (cube : (decoded e j).1 = (decoded e k).1) (i i' : Position e 0)
    (he : old e 0 w j i = old e 0 v k i') :
    raw (shape 0).N 1 (D e) (seed e w j)
      (orient (flip (decoded e j).1) (coarseSize e) (i.val / copiesPer e)) =
    raw (shape 0).N 1 (D e) (seed e v k)
      (orient (flip (decoded e j).1) (coarseSize e) (i'.val / copiesPer e)) := by
  rw [old_eq, old_eq, ← cube] at he
  have hp := (push (decoded e j).1).injective ((finCongr (realized 0 e)).injective he)
  have hc := congrArg (fun z => ((pack (shape 0)).symm z).1.val) hp
  rw [Expansion.projected, Expansion.projected] at hc
  have turn (z : Position e 0) :
      (order (flip (decoded e j).1) (slotAt e z)).val / copiesPer e =
      orient (flip (decoded e j).1) (coarseSize e) (z.val / copiesPer e) := by
    have hN := side_count e
    have hW : 0 < copiesPer e := Wpos _ _ _
    have eq : (order (flip (decoded e j).1) (slotAt e z)).val =
        orient (flip (decoded e j).1) (Rule.length e 0) z.val := by
      cases flip (decoded e j).1
      · rfl
      · change D e * width (shape 0) (D e) (K e) - (z.val + 1) =
          Rule.length e 0 - (z.val + 1)
        exact congrArg (fun t => t - (z.val + 1)) (slot_count e).symm
    rw [eq]
    have hh := reflect_floor (N := coarseSize e) hW (flip (decoded e j).1) (z.isLt.trans_eq hN)
    exact (congrArg (fun t => orient (flip (decoded e j).1) t z.val / copiesPer e) hN).trans hh
  exact (congrArg (raw (shape 0).N 1 (D e) (seed e w j)) (turn i).symm).trans
    (hc.trans (congrArg (raw (shape 0).N 1 (D e) (seed e v k)) (turn i')))
end ToralAbC.Symbolic.DepthOne
