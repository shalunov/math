import IU891LostInput
import IU881Obstacle

/-! The remaining §8.9.1 random-row witness implies the exact §8.8.1
    obstruction in the same model. This implication stops at failureCode. -/
namespace IU891.Ordered
universe u
set_option autoImplicit false
variable {M : IU823FO.Model.{u}} {W T : Word M} {F : M.obj}

theorem failureCode_of_noComputedInput (ad : IU823FO.AD M)
    (h : NoComputedInput W T F) : IU881.Freeze.failureCode M :=
  (IU881.Freeze.code_equiv ad).mp
    (IU881.Freeze.lost_to_slice ad (lostRow_of_noComputedInput ad h))

end IU891.Ordered
