import VQuotient

/-! The configuration of a finite transition is a function of the entire
ordered history of the positive nodes. A book is selected per input tree. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

structure Config where
  r : ℕ
  u : ℕ
  step : u = r ∨ u = r+1
  groups : Pos

def history (T : Trees) (n : ℕ) := List.ofFn (fun i : Fin n => label T i.val)

def budget (T : Trees) (n : ℕ) : Pos :=
  ⟨2^(2*Scale.R (n+1)^2+1+Encodable.encode (history T (n+1))),pow_pos (by decide) _⟩

def config (T : Trees) (n : ℕ) : Config :=
  ⟨rank T n,rank T (n+1),rank_step T n,budget T n⟩

theorem groups_large (T : Trees) (n : ℕ) :
    2*Scale.R (n+1)^2 < (config T n).groups.val :=
  lt_of_le_of_lt ((Nat.le_succ _).trans (Nat.le_add_right _ _)) Nat.lt_two_pow_self

theorem config_injective (T U : Trees) (n : ℕ) (h : config T n = config U n) :
    history T (n+1) = history U (n+1) := by
  have hh := congrArg (fun C : Config => C.groups.val) h
  unfold config budget at hh
  dsimp only at hh
  have he := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective hh
  exact Encodable.encode_injective (Nat.add_left_cancel he)

def Config.frame (C : Config) (n : ℕ) (a : Angle) (s : Pos)
    (h : s.val = Scale.rows n C.r) : Frame n a s :=
  ⟨C.r,C.u,C.step,h,C.groups⟩

def Config.stepWords (C : Config) (n : ℕ) (a : Angle) (s : Pos)
    (l : List (Pos × Pos × Pos)) : Words Bits n a s :=
  if h : s.val = Scale.rows n C.r then (C.frame n a s h).entry l
  else Rows.nextWords n a s l

theorem Config.used (C : Config) (n : ℕ) (a : Angle) (s : Pos)
    (l : List (Pos × Pos × Pos)) (h : s.val = Scale.rows n C.r) :
    C.stepWords n a s l = (C.frame n a s h).entry l := by
  unfold stepWords
  exact dite_eq_left h

def book (T : Trees) : Book Bits where
  initial := Plan.start
  rows := Plan.base
  words n := (config T n).stepWords n

variable (T : Trees) (e : Tolerances)

abbrev run := (book T).path e
abbrev phase (n : ℕ) := (run T e).phase e n
abbrev height (n : ℕ) := (phase T e n).s.val
abbrev actual (n : ℕ) := (book T).entry e n
abbrev angle (n : ℕ) := (phase T e n).a

theorem height_next (n : ℕ) :
    height T e (n+1) = height T e n * (actual T e n).ratio.val := by
  unfold height phase
  rw [Recipe.recurrence]
  rfl

theorem height_eq (n : ℕ) : height T e n = Scale.rows n (rank T n) := by
  induction n with
  | zero => exact Scale.initial.symm
  | succ n ih =>
    rw [height_next]
    let U := phase T e n
    let C := config T n
    change U.s.val * (C.stepWords n U.a U.s U.past).ratio.val = _
    rw [C.used _ _ _ _ ih]
    exact (C.frame n U.a U.s ih).output

def frame (n : ℕ) := (config T n).frame n (angle T e n) (phase T e n).s (height_eq T e n)

theorem realized (n : ℕ) :
    actual T e n = (frame T e n).entry (phase T e n).past :=
  (config T n).used _ _ _ _ (height_eq T e n)

theorem k_eq (n : ℕ) :
    ((run T e).step e n).k.val = (frame T e n).grid.k :=
  congrArg (fun W : Words Bits n (angle T e n) (phase T e n).s => Twist.blocks n (angle T e n).q * W.c.val) (realized T e n)

abbrev ell (n : ℕ) := ((run T e).ell e n).val

theorem late (n : ℕ) :
    max (4*Scale.R (n+2)^2) (9*(Rows.prevEll (phase T e n).past)^2) + 2 ≤ ell T e n := by
  have hl : (actual T e n).lower ≤ ell T e n := ((run T e).parameters e n).1
  rw [realized] at hl
  exact hl

end ToralAbC.Nested.Variable
