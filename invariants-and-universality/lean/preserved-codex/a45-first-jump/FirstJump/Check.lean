import FirstJump.OrdinaryClient
import FirstJump.InternalClient
import FirstJump.TransferBridge
import FirstJump.MassInternal

/-! Independent integration client. the prerequisite checks precede
the entry point in MainClient. -/
open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (fairHaar)
open RR (Cone At Lift)
namespace FirstJump
variable {H : ActualDegrees → ActualDegrees}

/-- A cofinal consequence for every random minimum and every local
representative of the given degree. This is where the ordinary transfer
provider meets the literal open test criterion. -/
theorem every_minimum (d : Cone (At H ActualTuringLe)) (t : Cofinal (At H Tested)) :
    ∀ b, ∃ x, ActualTuringLe b x ∧ ∀ f, H (actualDegree x) = actualDegree f →
      ∀ z, Minima.RandomMinimum x z → ∃ V W : ℕ → Set Tape,
        Minima.UniformOpen f V ∧ Minima.UniformOpen (jumpTape x) W ∧
        ∀ n, z ∈ V n ∧ V n ⊆ W n ∧ fairHaar (W n) ≤ fairTestBudget n :=
  cofinal_every_minimum d t

theorem interval_every_minimum (h : ∃ f, Measurable f ∧ Lift H f) (a : Cone (At H Interval)) :
    Cone (fun x => H (actualDegree x) = actualDegree x) ∨
      Cofinal (fun x => ∀ f, H (actualDegree x) = actualDegree f →
        ∀ z, Minima.RandomMinimum x z → Transfer.LiteralTests x f z) := by
  have d : Cone (At H ActualTuringLe) := by
    obtain ⟨b,k⟩ := a
    exact ⟨b,fun x t => by obtain ⟨y,e,l,_⟩ := k x t; exact ⟨y,e,l⟩⟩
  exact (interval_cases h a).imp_right fun u =>
    cofinal_every_minimum d (nonbase_to_tested d (shared_to_nonbase (cone_cofinal u)))

#check every_minimum
#check interval_every_minimum
#check FirstJump.MassInternal.threshold
#check FirstJump.MassInternal.effectively_closed
#check FirstJump.RecoveryInternal.recover
#print axioms every_minimum
#print axioms interval_every_minimum
#print axioms FirstJump.MassInternal.threshold
#print axioms FirstJump.MassInternal.effectively_closed
#print axioms FirstJump.RecoveryInternal.recover
end FirstJump
