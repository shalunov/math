import PrintedRawMissingFairSplit841

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

abbrev RawFamily := Tape → Set Tape

def Incidence (A : RawFamily) : Set (Tape × Tape) :=
  {p | p.2 ∈ A p.1}

def BorelCountable (A : RawFamily) : Prop :=
  MeasurableSet (Incidence A) ∧ ∀ x, (A x).Countable

def SaturatedFor (R : Setoid Tape) (A : RawFamily) : Prop :=
  ∀ x x' : Tape, R.r x x' → A x = A x'

def rawSuccess (A : RawFamily) (x z : Tape) (B : ℕ → Set Tape) : Prop :=
  (A (join (x, z)) \ ⋃ n, B n).Nonempty

theorem survivors_eq (A : RawFamily) (x z : Tape) (B : ℕ → Set Tape) :
    A (join (x, z)) \ ⋃ n, B n = {y | y ∈ A (join (x, z)) ∧ ∀ n, y ∉ B n} := by
  ext y
  simp

theorem rawSuccess_iff (A : RawFamily) (x z : Tape) (B : ℕ → Set Tape) :
    rawSuccess A x z B ↔ ∃ y, y ∈ A (join (x, z)) ∧ ∀ n, y ∉ B n := by
  unfold rawSuccess
  rw [survivors_eq]
  rfl

end InvariantsUniversality.Chapter8.YuRawCone8114
