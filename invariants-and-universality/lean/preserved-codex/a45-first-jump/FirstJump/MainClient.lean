import FirstJump.Theorem
import FirstJump.Check

/-! Standalone expanded statement check, including §7. Level n of each
oracle program is the paper's positive test level n + 1. -/
open Set MeasureTheory Filter
open scoped Topology ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (fairHaar)
open FirstJump.Generic
namespace FirstJump.MainClient
noncomputable section
variable (H : ActualDegrees → ActualDegrees)

def i := ∃ b, ∀ x, ActualTuringLe b x →
  ∃ y, H (actualDegree x) = actualDegree y ∧ ActualTuringLe (jumpTape x) y

def ii := ∀ b, ∃ x, ActualTuringLe b x ∧
  ∃ y, H (actualDegree x) = actualDegree y ∧
    ∃ r, MartinLofRelative x r ∧ ActualTuringLe r (jumpTape x) ∧ ActualTuringLe r y

def iii := ∀ b, ∃ x, ActualTuringLe b x ∧
  ∃ y, H (actualDegree x) = actualDegree y ∧
    ∃ d, ActualTuringLe d (jumpTape x) ∧ ActualTuringLe d y ∧
      ¬∃ z, MartinLofRelative (join (x,d)) z ∧ ActualTuringLe d (join (x,z))

def iv := ∀ b, ∃ x, ActualTuringLe b x ∧
  ∃ y, H (actualDegree x) = actualDegree y ∧
    ∃ m, MartinLofRelative x m ∧
      (∃ a d c, ActualTotalRecursiveIn (tapeOracle x) a ∧
        ActualTotalRecursiveIn (tapeOracle x) d ∧ ActualTotalRecursiveIn (tapeOracle x) c ∧
        Monotone (fun j => ((a j : ℝ) - d j) / ((c j : ℝ) + 1)) ∧
        Tendsto (fun j => ((a j : ℝ) - d j) / ((c j : ℝ) + 1)) atTop
          (𝓝 (RR.Binary.number m).val)) ∧
      ∃ a b : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) a ∧
        Nat.RecursiveIn (tapeOracle (jumpTape x)) b ∧ ∀ n,
          m ∈ oracleEnumeratedLevel a n ∧
          fairHaar (oracleEnumeratedLevel a n \ oracleEnumeratedLevel b n) = 0 ∧
          fairHaar (oracleEnumeratedLevel b n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (n+1)

variable (lift : ∃ f : Tape → Tape, Measurable f ∧
  ∀ x, H (actualDegree x) = actualDegree (f x))
include lift

theorem theorem1 (d : ∃ b, ∀ x, ActualTuringLe b x →
    ∃ y, H (actualDegree x) = actualDegree y ∧ ActualTuringLe x y) :
    (i H ↔ ii H) ∧ (ii H ↔ iii H) ∧ (iii H ↔ iv H) := borel H lift d

theorem interval (a : ∃ b, ∀ x, ActualTuringLe b x →
    ∃ y, H (actualDegree x) = actualDegree y ∧ ActualTuringLe x y ∧
      ActualTuringLe y (jumpTape x)) :
    (∃ b, ∀ x, ActualTuringLe b x → H (actualDegree x) = actualDegree x) ∨
    (∃ b, ∀ x, ActualTuringLe b x → H (actualDegree x) = actualDegree (jumpTape x)) :=
  borel_interval H lift a

variable (strict : ∃ b, ∀ x, ActualTuringLe b x →
  ∃ y, H (actualDegree x) = actualDegree y ∧ (ActualTuringLe x y ∧ ¬ ActualTuringLe y x) ∧
    ActualTuringLe y (jumpTape x))
include strict

theorem prescribed :
    ∃ c, ∀ b, ActualTuringLe c b → ∀ y, H (actualDegree b) = actualDegree y →
      ∀ g, MeetsDense (jumpTape y) g →
        ActualTuringLe (jumpTape (join (b,g))) (join (jumpTape b,g)) ∧
        ActualTuringLe (join (jumpTape b,g)) (join (y,g)) ∧
        ∀ v, H (actualDegree (join (b,g))) = actualDegree v →
        ∀ r, MartinLofRelative (join (b,g)) r → ActualTuringLe r v →
          ComputableApproximation (join (y,g)) r (fun _ => r) ∧
          {e | Coincides b (fun _ => r) e}.Finite :=
  Generic.prescribed (borel_strict_interval lift strict)

theorem witness :
    ∃ c, ∀ b, ActualTuringLe c b → ∀ y, H (actualDegree b) = actualDegree y →
      ∀ g, MeetsDense (jumpTape y) g →
      ∃ r, MartinLofRelative (join (b,g)) r ∧
        (∀ v, H (actualDegree (join (b,g))) = actualDegree v → ActualTuringLe r v) ∧
        ComputableApproximation (join (y,g)) r (fun _ => r) ∧
        {e | Coincides b (fun _ => r) e}.Finite :=
  prescribed_witness (borel_strict_interval lift strict)

#print i
#print ii
#print iii
#print iv
#check theorem1
#check interval
#check borel_strict_interval
#check prescribed
#check witness
#check tested_to_jump
#check Shifted.recover_selected
#print axioms theorem1
#print axioms interval
#print axioms borel_strict_interval
#print axioms prescribed
#print axioms witness
#print axioms tested_to_jump
#print axioms Shifted.recover_selected
end
end FirstJump.MainClient
