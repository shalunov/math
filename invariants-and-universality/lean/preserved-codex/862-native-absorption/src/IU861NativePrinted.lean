import IU862NativePhysicalFinal
import IU862NativeTensorCoherence

/-! Determination by finite marginals (8.6.1). All sets, row
probabilities, degree classes, and sequence graphs are interpreted
on the same supplied set model. The completed independent law is the
canonical Borel product constructed from its literal row cylinders. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

theorem printed_determination_by_finite_marginals_8_6_1
    (ad : AD M) {laws W : M.obj} (r : GenuineRepresentingRows M laws W) :
    ∃ Q : M.obj, FiniteTensorRoster M Q W ∧
      FiniteWeightTower M Q W ∧
      Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧
      InitialLaw M (ActualDegreeFull M laws) Q ∧
      ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws := by
  obtain ⟨Q,T⟩ := actual_finite_tensor_roster W r.2.1 (fun n => (r.2.2 n).2.1)
  have tower : FiniteWeightTower M Q W := by
    rcases T with ⟨_,_,lawful,weights,stepwise,pushes⟩
    exact ⟨lawful,weights,stepwise,pushes⟩
  exact ⟨Q,T,tower,degree_determination_from_actual_tower r ad tower⟩

end IU862.Native.Arithmetic
end
