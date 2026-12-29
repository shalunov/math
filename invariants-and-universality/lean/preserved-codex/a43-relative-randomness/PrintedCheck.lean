import RR.EditionXII
open MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open scoped Classical

namespace Printed
universe u
noncomputable section

def indexDomain (e : ℕ) (x : Tape) : Tape :=
  fun i => decide (∃ a, Evaluates (tapeNat x) (exprAt e) i a)

def borelDegrees : Prop :=
  ∀ H : ActualDegrees → ActualDegrees,
    (∃ f : Tape → Tape, Measurable f ∧ ∀ x, H (actualDegree x) = actualDegree (f x)) →
    (∃ b : Tape, ∀ x, ActualTuringLe b x →
      ∃ y, H (actualDegree x) = actualDegree y ∧ ActualTuringLe x y ∧ ¬ActualTuringLe y x) →
    (∃ c : Tape, ∀ x, ActualTuringLe c x →
      ∃ y, H (actualDegree x) = actualDegree y ∧ ∃ r, ActualTuringLe r y ∧ MartinLofRelative x r) ∧
    ((∃ d : Tape, ∀ x, ActualTuringLe d x →
      ∃ y, H (actualDegree x) = actualDegree y ∧
        ∃ e : ℕ, actualDegree (indexDomain e x) = actualDegree y) →
        ∃ h : Tape, ∀ x, ActualTuringLe h x → H (actualDegree x) = actualDegree (jumpTape x))

def historical : Prop :=
  ¬∃ e : ℕ,
    (∀ x y, actualDegree x = actualDegree y →
       actualDegree (indexDomain e x) = actualDegree (indexDomain e y)) ∧
    ∀ x, (ActualTuringLe x (indexDomain e x) ∧ ¬ActualTuringLe (indexDomain e x) x) ∧
      (ActualTuringLe (indexDomain e x) (jumpTape x) ∧
        ¬ActualTuringLe (jumpTape x) (indexDomain e x))

theorem exact_borel : borelDegrees := RR.borel_degree

theorem exact_sacks : historical := RR.sacks

/-- Walsh §6, with the operator and the single index both explicit. -/
theorem sacks_operator :
    ¬∃ W : Tape → Tape,
      (∃ e : ℕ, ∀ A, W A = indexDomain e A) ∧
      (∀ A B, actualDegree A = actualDegree B → actualDegree (W A) = actualDegree (W B)) ∧
      ∀ A, (ActualTuringLe A (W A) ∧ ¬ActualTuringLe (W A) A) ∧
        (ActualTuringLe (W A) (jumpTape A) ∧ ¬ActualTuringLe (jumpTape A) (W A)) := by
  rintro ⟨W,⟨e,w⟩,h,k⟩
  have q : W = indexDomain e := funext w
  subst W
  exact exact_sacks ⟨e,h,k⟩

/-- A fixed expression gives one uniform domain index before the oracle. -/
theorem sacks_program :
    ¬∃ W : Tape → Tape,
      (∃ c : Expr, ∀ A i, W A i = true ↔ ∃ a, Evaluates (tapeNat A) c i a) ∧
      (∀ A B, actualDegree A = actualDegree B → actualDegree (W A) = actualDegree (W B)) ∧
      ∀ A, (ActualTuringLe A (W A) ∧ ¬ActualTuringLe (W A) A) ∧
        (ActualTuringLe (W A) (jumpTape A) ∧ ¬ActualTuringLe (jumpTape A) (W A)) := by
  rintro ⟨W,⟨c,w⟩,h,k⟩
  refine sacks_operator ⟨W,⟨exprIndex c,fun A => ?_⟩,h,k⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [w,indexDomain,decide_eq_true_eq,exprAt_index]

example : RR.Internal.ADTheorem.{u} ∧ RR.BorelDegreeTheorem := RR.editionXII_A43
example : RR.Internal.GraphTheorem.{u} ∧ RR.BorelDegreeTheorem := RR.editionXII_graph
example : RR.Internal.ADTheorem.{u} ∧ RR.BorelDegreeTheorem ∧ historical :=
  RR.editionXII_with_Sacks

end
end Printed

#check RR.editionXII_A43
#check RR.editionXII_graph
#check RR.editionXII_with_Sacks
#check RR.borel_degree
#check RR.borel
#check RR.fixed_index
#check RR.sacks
#print axioms RR.editionXII_A43
#print axioms RR.editionXII_graph
#print axioms RR.editionXII_with_Sacks
#print axioms RR.borel_degree
#print axioms RR.borel
#print axioms RR.fixed_index
#print axioms RR.sacks
#print axioms Printed.exact_borel
#print axioms Printed.exact_sacks
#check Printed.sacks_operator
#check Printed.sacks_program
#print axioms Printed.sacks_operator
#print axioms Printed.sacks_program
