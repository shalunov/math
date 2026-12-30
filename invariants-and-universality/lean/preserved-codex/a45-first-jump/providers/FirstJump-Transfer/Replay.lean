import FirstJump.Transfer

open FirstJump.Transfer
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open MeasureTheory Filter
open scoped Topology

/-- Specialization to the Minima provider with one pair of uniform opens. -/
example (y f m : Tape) (hf : ActualTuringLe y f)
    (h : FirstJump.Minima.CommonTest y f) (hm : FirstJump.Minima.RandomMinimum y m) :
    ∃ V W : ℕ → Set Tape, FirstJump.Minima.UniformOpen f V ∧
      FirstJump.Minima.UniformOpen (jumpTape y) W ∧
      ∀ n, m ∈ V n ∧ V n ⊆ W n ∧ fairHaar (W n) ≤ fairTestBudget n :=
  FirstJump.Transfer.transfer hf h hm

/-- The consumer passes two raw programs and two left approximations. -/
example (y f r z : Tape) (hf : ActualTuringLe y f) (hr : MartinLofRelative y r)
    (hz : MartinLofRelative y z)
    (A B : ℕ → ℝ)
    (ar : RC (tapeOracle y) A) (br : RC (tapeOracle y) B)
    (am : Monotone A) (bm : Monotone B)
    (atend : Tendsto A atTop (𝓝 (RR.Binary.number z).val))
    (btend : Tendsto B atTop (𝓝 (RR.Binary.number r).val))
    (p q : ℕ →. ℕ) (hp : Nat.RecursiveIn (tapeOracle f) p)
    (hq : Nat.RecursiveIn (tapeOracle (jumpTape y)) q)
    (h : ∀ n, r ∈ oracleEnumeratedLevel p n ∧
      fairHaar (oracleEnumeratedLevel p n \ oracleEnumeratedLevel q n) = 0 ∧
      fairHaar (oracleEnumeratedLevel q n) ≤ fairTestBudget n) :
    ∃ u w : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle f) u ∧
      Nat.RecursiveIn (tapeOracle (jumpTape y)) w ∧
      ∀ n, z ∈ oracleEnumeratedLevel u n ∧ oracleEnumeratedLevel u n ⊆ oracleEnumeratedLevel w n ∧
        fairHaar (oracleEnumeratedLevel w n) ≤ fairTestBudget n :=
  transfer_programs hf hr ⟨B,br,bm,btend⟩ hz ⟨A,ar,am,atend⟩ hp hq h

#print FirstJump.Transfer.RC
#print FirstJump.Transfer.LeftCE
#print FirstJump.Transfer.Levels
#print FirstJump.Minima.TwoTests
#print FirstJump.Minima.CommonTest
#print FirstJump.Minima.RandomMinimum
#print FirstJump.Minima.LeftCE
#print FirstJump.Transfer.LiteralTests
#check FirstJump.Transfer.transfer
#check FirstJump.Transfer.transfer_rational
#check FirstJump.Transfer.transfer_leftCE
#check FirstJump.Transfer.commonTest_iff
#check FirstJump.Transfer.transfer_programs
#check FirstJump.Transfer.leftCE_iff_signed
#check FirstJump.Transfer.leftCE_of_codes
#check FirstJump.Transfer.leftCE_of_prefixes
#check FirstJump.Transfer.interp_program
#print axioms FirstJump.Transfer.transfer
#print axioms FirstJump.Transfer.transfer_rational
#print axioms FirstJump.Transfer.transfer_leftCE
#print axioms FirstJump.Transfer.commonTest_iff
#print axioms FirstJump.Transfer.transfer_programs
#print axioms FirstJump.Transfer.dyadic_effective
#print axioms FirstJump.Transfer.interp_graph
#print axioms FirstJump.Transfer.interp_program
#print axioms FirstJump.Transfer.move_dyadic
#print axioms FirstJump.Transfer.interp_lipschitz
#print axioms FirstJump.Transfer.interp_limit
#print axioms FirstJump.Transfer.binary
#print axioms FirstJump.Transfer.leftCE_iff_signed
#print axioms FirstJump.Transfer.scalar_sum
#print axioms FirstJump.Transfer.PrefixData.law
#print axioms FirstJump.Transfer.PrefixData.dyadic_inter
#print axioms FirstJump.Transfer.PrefixData.dyadic_mono
#print axioms FirstJump.Transfer.Intervals.trim
