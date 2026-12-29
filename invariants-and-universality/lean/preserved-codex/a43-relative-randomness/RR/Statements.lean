import IUYuHalting

/-! Statement layer, ordinary ZFC reading. All programs and tests are the
Chapter 8 programs and tests. These propositions are targets, not theorems. -/
open MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.RelativeRandomness
namespace RR
noncomputable section
open scoped Classical

def Strict (x y : Tape) := ActualTuringLe x y ∧ ¬ ActualTuringLe y x

def Invariant (f : Tape → Tape) :=
  ∀ x y, actualDegree x = actualDegree y → actualDegree (f x) = actualDegree (f y)

def Cone (P : Tape → Prop) : Prop :=
  ∃ b, ∀ x, ActualTuringLe b x → P x

/-- Oracle domain, with the index fixed before the oracle. -/
def W (e : ℕ) (x : Tape) : Tape := fun i =>
  decide (∃ a, Evaluates (tapeNat x) (exprAt e) i a)

def DegreeCE (x y : Tape) := ∃ e, actualDegree (W e x) = actualDegree y

def RandomBelow (x y : Tape) := ∃ r, ActualTuringLe r y ∧ MartinLofRelative x r

def BorelTheorem : Prop :=
  ∀ f : Tape → Tape, Measurable f → Invariant f →
    Cone (fun x => Strict x (f x)) →
    Cone (fun x => RandomBelow x (f x)) ∧
    (Cone (fun x => DegreeCE x (f x)) →
      Cone (fun x => actualDegree (f x) = actualDegree (jumpTape x)))

/-- Negation of the existence asked in Walsh, Definition 6.1--2 and Question 6.3. -/
def WalshNegative : Prop :=
  ¬ ∃ e : ℕ, Invariant (W e) ∧
    ∀ x, Strict x (W e x) ∧ Strict (W e x) (jumpTape x)

end
end RR
