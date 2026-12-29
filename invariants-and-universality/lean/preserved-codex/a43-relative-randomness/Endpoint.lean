import RR.Sacks
open MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open scoped Classical

-- Separate client of the compiled theorem. Expand the predicates and quantifiers.
example :
    ∀ f : Tape → Tape, Measurable f →
    (∀ x y, actualDegree x = actualDegree y → actualDegree (f x) = actualDegree (f y)) →
    (∃ b : Tape, ∀ x, ActualTuringLe b x →
        ActualTuringLe x (f x) ∧ ¬ ActualTuringLe (f x) x) →
    (∃ c : Tape, ∀ x, ActualTuringLe c x →
        ∃ r, ActualTuringLe r (f x) ∧ MartinLofRelative x r) ∧
    ((∃ d : Tape, ∀ x, ActualTuringLe d x → ∃ e : ℕ,
        actualDegree (fun i => decide (∃ a, Evaluates (tapeNat x) (exprAt e) i a)) =
          actualDegree (f x)) →
      ∃ h : Tape, ∀ x, ActualTuringLe h x → actualDegree (f x) = actualDegree (jumpTape x)) :=
  RR.borel

example :
    ∀ H : ActualDegrees → ActualDegrees,
      (∃ f : Tape → Tape, Measurable f ∧ ∀ x, H (actualDegree x) = actualDegree (f x)) →
      (∃ b : Tape, ∀ x, ActualTuringLe b x →
        ∃ y, H (actualDegree x) = actualDegree y ∧ ActualTuringLe x y ∧ ¬ ActualTuringLe y x) →
      (∃ c : Tape, ∀ x, ActualTuringLe c x →
        ∃ y, H (actualDegree x) = actualDegree y ∧ ∃ r, ActualTuringLe r y ∧ MartinLofRelative x r) ∧
      ((∃ d : Tape, ∀ x, ActualTuringLe d x →
        ∃ y, H (actualDegree x) = actualDegree y ∧ ∃ e : ℕ,
          actualDegree (RR.W e x) = actualDegree y) →
        ∃ h : Tape, ∀ x, ActualTuringLe h x → H (actualDegree x) = actualDegree (jumpTape x)) :=
  RR.borel_degree

example :
    ¬ ∃ e : ℕ,
      (∀ x y, actualDegree x = actualDegree y →
        actualDegree (RR.W e x) = actualDegree (RR.W e y)) ∧
      ∀ x, (ActualTuringLe x (RR.W e x) ∧ ¬ ActualTuringLe (RR.W e x) x) ∧
        (ActualTuringLe (RR.W e x) (jumpTape x) ∧ ¬ ActualTuringLe (jumpTape x) (RR.W e x)) :=
  RR.sacks

#print axioms RR.borel
#print axioms RR.borel_degree
#print axioms RR.sacks

