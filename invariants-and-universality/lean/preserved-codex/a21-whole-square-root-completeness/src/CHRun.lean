import CHSkew

/-! Select the bank on the actual dependent phase. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

def transition (C : Config) (n : ℕ) (a : Angle) (s : Pos)
    (past : List (Pos × Pos × Pos)) : Words Bits n a s :=
  if h : s.val = Scale.rows n C.r then
    (Bank.mk (C.frame n a s h)).entry past
  else Rows.nextWords n a s past

def program (T : Trees) : Book Bits where
  initial := Plan.start
  rows := Plan.base
  words n := transition (config T n) n

variable (T : Trees) (e : Tolerances)

abbrev path := (program T).path e
abbrev stage (n : ℕ) := (path T e).phase e n
abbrev W (n : ℕ) := (program T).entry e n
abbrev θ (n : ℕ) := (stage T e n).a
abbrev H (n : ℕ) := (stage T e n).s
abbrev reps (n : ℕ) := ((path T e).ell e n).val

theorem heights (n : ℕ) : (H T e n).val = Scale.rows n (Variable.rank T n) := by
  induction n with
  | zero => exact Scale.initial.symm
  | succ n ih =>
    let p := stage T e n
    have he : (H T e (n+1)).val = p.s.val *
        (transition (config T n) n p.a p.s p.past).ratio.val := by
      unfold H stage
      rw [Recipe.recurrence]
      rfl
    have hp : p.s.val = Scale.rows n (config T n).r := ih
    rw [he,transition,dite_eq_left hp]
    exact ((config T n).frame n p.a p.s ih).output

def bank (n : ℕ) : Bank n (θ T e n) (H T e n) :=
  ⟨(config T n).frame n (θ T e n) (H T e n) (heights T e n)⟩

theorem used (n : ℕ) : W T e n = (bank T e n).entry (stage T e n).past :=
  dite_eq_left (heights T e n)

theorem cols (n : ℕ) : ((path T e).step e n).k.val = (bank T e n).k :=
  congrArg (fun P : Words Bits n (θ T e n) (H T e n) => Twist.blocks n (θ T e n).q * P.c.val)
    (used T e n)

theorem denom (n : ℕ) : (θ T e (n+1)).q =
    (bank T e n).k * reps T e n * (θ T e n).q * (θ T e n).q := by
  rw [← cols]
  unfold θ stage
  rw [Recipe.recurrence]
  rfl

theorem repeats (n : ℕ) : 4*Scale.R (n+2)^2+2 ≤ reps T e n := by
  have h : (W T e n).lower ≤ reps T e n := ((path T e).parameters e n).1
  rw [used] at h
  exact (Nat.add_le_add_right (le_max_left _ _) 2).trans h

def advanceStep (C : Config) (e : Tolerances) (n : ℕ) (P : Phase Bits n) :=
  let m := Instruction.move P (transition C n P.a P.s P.past).instruction e
  m.nextPhase (m.late e)

theorem staged (n : ℕ) : stage T e (n+1) =
    advanceStep (config T n) e n (stage T e n) := (path T e).recurrence e n

theorem same_stage {S : Trees} {n : ℕ} (h : through S T n) :
    stage S e n = stage T e n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [staged,staged,h.same,ih h.before]

end ToralAbC.Nested.Channel
