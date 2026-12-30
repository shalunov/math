import RR.Interfaces

/-! Separate literal comparator for the ordinary Borel-lift branch of A.4.3. -/
open MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (fairHaar)

namespace FirstJump.OrdinaryStatementAudit
noncomputable section

def Relative (x r : Tape) :=
  ∀ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) f →
    (∀ j : ℕ, fairHaar (oracleEnumeratedLevel f j) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) →
    ∃ j, r ∉ oracleEnumeratedLevel f j

theorem relative_exact (x r : Tape) : MartinLofRelative x r ↔ Relative x r := Iff.rfl

def Domain (e : ℕ) (x : Tape) : Tape :=
  fun i => decide (∃ a, Evaluates (tapeNat x) (exprAt e) i a)

def BorelStatement : Prop :=
  ∀ H : ActualDegrees → ActualDegrees,
    (∃ f : Tape → Tape, Measurable f ∧ ∀ x, H (actualDegree x) = actualDegree (f x)) →
    (∃ b, ∀ x, ActualTuringLe b x →
      ∃ v, H (actualDegree x) = actualDegree v ∧ ActualTuringLe x v ∧ ¬ActualTuringLe v x) →
    (∃ b, ∀ x, ActualTuringLe b x →
      ∃ v, H (actualDegree x) = actualDegree v ∧ ∃ r, ActualTuringLe r v ∧ Relative x r) ∧
    ((∃ b, ∀ x, ActualTuringLe b x →
      ∃ v, H (actualDegree x) = actualDegree v ∧
        ∃ e : ℕ, actualDegree (Domain e x) = actualDegree v) →
      ∃ b, ∀ x, ActualTuringLe b x → H (actualDegree x) = actualDegree (jumpTape x))

theorem degree_exact : RR.BorelDegreeTheorem ↔ BorelStatement := Iff.rfl
theorem invariant_exact : BorelStatement ↔ RR.BorelTheorem := RR.quotient_iff
end
end FirstJump.OrdinaryStatementAudit

#print FirstJump.OrdinaryStatementAudit.Relative
#print FirstJump.OrdinaryStatementAudit.BorelStatement
#print axioms FirstJump.OrdinaryStatementAudit.relative_exact
#print axioms FirstJump.OrdinaryStatementAudit.degree_exact
#print axioms FirstJump.OrdinaryStatementAudit.invariant_exact
