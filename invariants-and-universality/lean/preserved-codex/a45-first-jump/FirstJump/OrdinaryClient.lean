import FirstJump.Borel
import FirstJump.MinimaBridge
import FirstJump.MajorBridge

open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (fairHaar)
open FirstJump.Recovery

namespace FirstJump.OrdinaryClient
variable {H : ActualDegrees → ActualDegrees}

/-- Check the full three-arrow chain using ordinary degree representatives.
The last quantifier spells out the two uniform oracle enumerations. -/
theorem forward (h : ∃ b, ∀ x, ActualTuringLe b x →
    ∃ f, H (actualDegree x) = actualDegree f ∧ ActualTuringLe (jumpTape x) f) :
    ∀ b, ∃ x, ActualTuringLe b x ∧ ∃ y, H (actualDegree x) = actualDegree y ∧
      ∃ m, MartinLofRelative x m ∧ LeftCE x m ∧
      ∃ a b : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle y) a ∧
        Nat.RecursiveIn (tapeOracle (jumpTape x)) b ∧ ∀ n,
          m ∈ oracleEnumeratedLevel a n ∧
          fairHaar (oracleEnumeratedLevel a n \ oracleEnumeratedLevel b n) = 0 ∧
          fairHaar (oracleEnumeratedLevel b n) ≤ fairTestBudget n := by
  have d : RR.Cone (RR.At H ActualTuringLe) := by
    obtain ⟨b,hb⟩ := h
    refine ⟨b,fun x l => ?_⟩
    obtain ⟨f,e,v⟩ := hb x l
    exact ⟨f,e,ActualTuringLe.trans (le_jumpTape x) v⟩
  exact nonbase_to_tested d (shared_to_nonbase (jump_shared h))

theorem after_selection (D : Selection H) (S : Coding.Schedule) (L : Limits D S)
    (a : Adjoins H) (h : RR.Cone (RR.At H ActualTuringLe)) :
    ∃ b, ∀ x, ActualTuringLe b x →
    ∃ f, H (actualDegree x) = actualDegree f ∧ ActualTuringLe (jumpTape x) f :=
  recover_cone D S L a h

#check FirstJump.BorelTheorem
#check FirstJump.BorelInterval
#check FirstJump.jump_shared
#check FirstJump.shared_to_nonbase
#check FirstJump.nonbase_to_tested
#check FirstJump.interval_cases
#check FirstJump.prescribed_witness
#check FirstJump.Recovery.MajorBridge.simultaneous
#check FirstJump.Recovery.MajorBridge.inner
#check FirstJump.Recovery.recover
#check FirstJump.recover_cone
#check FirstJump.Recovery.Estimates.effectively_closed
#check FirstJump.Recovery.observation_trace
#check FirstJump.Observations.positive_observations
#print axioms forward
#print axioms after_selection
#print axioms FirstJump.interval_cases
#print axioms FirstJump.prescribed_witness
#print axioms FirstJump.Recovery.MajorBridge.simultaneous
#print axioms FirstJump.Recovery.MajorBridge.inner
#print axioms FirstJump.Recovery.recover
#print axioms FirstJump.Recovery.Estimates.effectively_closed
#print axioms FirstJump.Recovery.observation_trace
end FirstJump.OrdinaryClient
