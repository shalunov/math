import SliceOmit
import IU881Obstacle
namespace IU872.ZF.To823
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 1800000

/-- A single proof for the two alternatives in the original MarkGap.
The transformed internal graph need not choose any representative. -/
theorem marked_failureCode {D q L : X} (obj : z.model.Degrees D q L)
    (bad : z.model.MarkGap D q L) : IU881.Freeze.failureCode (face z) :=
  (IU881.Freeze.code_equiv (determinacy z)).mp (marked_failsSlice z obj bad)
end IU872.ZF.To823
