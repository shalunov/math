import IUYuRelativeGameOn871
import IUYuYtoBOn871
import IUYuFirstOracleOn871

open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114
universe u

def Law (f : Tape → Tape) : Prop :=
  ∀ A : Set Tape, MeasurableSet A →
    (∀ x y, actualTapeDegreeSame x y → (x ∈ A ↔ y ∈ A)) →
    ((∃ a : Tape, ∀ x : Tape, physicalTapeReducesTo a x → x ∈ f ⁻¹' A) ↔
      fairHaar A = 1)

def B : Prop :=
  ∃ f : Tape → Tape, Measurable f ∧
    (∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (f x) (f y)) ∧
    Law f

def Y : Prop :=
  ∃ g : Tape → Tape, Measurable g ∧
    (∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (g x) (g y)) ∧
    ∀ x, MartinLofRelative x (g x)

def U : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, {y | E x y}.Countable) →
    ∀ P : Set (X × Tape), MeasurableSet P →
    (∀ x, 0 < fairHaar (Prod.mk x ⁻¹' P)) →
    ∃ v : X → Tape, Measurable v ∧ (∀ x, (x, v x) ∈ P) ∧
      ∀ x y, E x y → actualTapeDegreeSame (v x) (v y)

theorem Y_implies_B : Y → B := yu_Y_implies_B_exists

end InvariantsUniversality.Chapter8.YuRawCone8114
