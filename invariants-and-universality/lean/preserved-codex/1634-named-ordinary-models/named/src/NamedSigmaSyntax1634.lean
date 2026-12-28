import CylinderTruth1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N : ZFSet.{u}} (U : Space N)

def fsigma_formula (N : ZFSet.{u}) (w : Nat → ZFSet.{u}) (D : ZFSet.{u}) :=
  host_formula N w D ∧ ClosedFormula N (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) D

set_option maxHeartbeats 7500000 in
def fsigma_test {w : Nat → ZFSet.{u}} (h : Params N w) :
    Test (root N w) (fsigma_formula N w) := by
  apply Test.and (host_test U h)
  unfold ClosedFormula PatchClosed
  repeat' first
    | apply hitTest U
    | apply Test.func U
    | apply Test.and
    | apply Test.iff
    | apply Test.not
    | apply Test.imp
    | apply exModel
    | apply exMember U
    | apply allMember U
    | apply markTest U
    | apply Test.edge U
    | apply Test.pairIs U
    | apply Test.mem
  all_goals uniform_def U h

set_option maxHeartbeats 6000000 in
theorem fsigma_test_code {M' : ZFSet.{u}} (V : Space M') {w v : Nat → ZFSet.{u}}
    (h : Params N w) (k : Params M' v) :
    (fsigma_test U h).code = (fsigma_test V k).code := rfl

variable (B : Ground M l) {Y D : ZFSet.{u}}

include B U in
theorem fsigma_formula_iff (ym : Y ∈ N) (dm : D ∈ N) :
    SquareFormula N Y D ∧ ClosedFormula N Y (cyls M) omega digits ∅ one D ↔
      UniversalSquare N Y D ∧ InternalFSigma N Y D := by
  rw [square_formula_iff U ym dm]
  exact and_congr_right fun h => closed_formula_iff B U ym h.2.1

end IU1634.Internal
