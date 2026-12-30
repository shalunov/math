import RR.Binary
import RR.Jump

/-! Theorem 1, ordinary Borel-lift reading. All comparisons are between
representatives of actual quotient degrees. The levels start at zero, as in
the original monograph, so the bound at level n is 2^(-(n+1)). -/
open Set MeasureTheory Filter
open scoped Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR (At Cone Lift)

namespace FirstJump
noncomputable section

def Cofinal (P : Tape → Prop) := ∀ b, ∃ x, ActualTuringLe b x ∧ P x
def AboveJump (x y : Tape) := ActualTuringLe (jumpTape x) y
def Interval (x y : Tape) := ActualTuringLe x y ∧ ActualTuringLe y (jumpTape x)
def Shared (x y : Tape) := ∃ r, MartinLofRelative x r ∧
  ActualTuringLe r (jumpTape x) ∧ ActualTuringLe r y
def Nonbase (x y : Tape) :=
  ∃ d, ActualTuringLe d (jumpTape x) ∧ ActualTuringLe d y ∧
    ¬∃ z, MartinLofRelative (join (x,d)) z ∧ ActualTuringLe d (join (x,z))

/-- A signed rational is encoded by the difference of two natural
numerators and the predecessor of a positive denominator. -/
def rational (a b c : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((a i : ℝ) - b i) / ((c i : ℝ) + 1)

def LeftCE (x m : Tape) : Prop :=
  ∃ a b c, ActualTotalRecursiveIn (tapeOracle x) a ∧
    ActualTotalRecursiveIn (tapeOracle x) b ∧ ActualTotalRecursiveIn (tapeOracle x) c ∧
    Monotone (rational a b c) ∧ Tendsto (rational a b c) atTop (𝓝 (RR.Binary.number m).val)

def TwoOpens (x y m : Tape) : Prop :=
  ∃ a b : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) a ∧
    Nat.RecursiveIn (tapeOracle (jumpTape x)) b ∧
    ∀ n, m ∈ oracleEnumeratedLevel a n ∧
      fairHaar (oracleEnumeratedLevel a n \ oracleEnumeratedLevel b n) = 0 ∧
      fairHaar (oracleEnumeratedLevel b n) ≤ fairTestBudget n

def Tested (x y : Tape) :=
  ∃ m, MartinLofRelative x m ∧ LeftCE x m ∧ TwoOpens x y m

def Criteria (H : ActualDegrees → ActualDegrees) : Prop :=
  (Cone (At H AboveJump) ↔ Cofinal (At H Shared)) ∧
  (Cofinal (At H Shared) ↔ Cofinal (At H Nonbase)) ∧
  (Cofinal (At H Nonbase) ↔ Cofinal (At H Tested))

def BorelTheorem : Prop :=
  ∀ H : ActualDegrees → ActualDegrees, (∃ f, Measurable f ∧ Lift H f) →
    Cone (At H ActualTuringLe) → Criteria H

def IntervalConclusion (H : ActualDegrees → ActualDegrees) : Prop :=
  Cone (fun x => H (actualDegree x) = actualDegree x) ∨
    Cone (fun x => H (actualDegree x) = actualDegree (jumpTape x))

def BorelInterval : Prop :=
  ∀ H : ActualDegrees → ActualDegrees, (∃ f, Measurable f ∧ Lift H f) →
    Cone (At H Interval) → IntervalConclusion H
end
end FirstJump
