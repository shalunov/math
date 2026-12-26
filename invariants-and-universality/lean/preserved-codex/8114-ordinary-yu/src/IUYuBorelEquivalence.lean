import IUYuUniformInner
import IUYuRunEnumerator

/-! Borel tests for relative randomness, inv:t:yu, in ordinary Lean mathematics.
The proof uses the original B, Y and U. The universe of the base in U is arbitrary.
No interpretation of the metatheory of ZF + DC is asserted. -/

namespace InvariantsUniversality.Chapter8.YuRawCone8114
universe u

theorem Y_implies_U : Y → U.{u} :=
  Y_implies_U_of_tree_inputs Numerical.positive_codes Numerical.positive_tail

theorem Y_iff_U : Y ↔ U.{u} := ⟨Y_implies_U, U_implies_Y⟩

theorem yu_borel_equivalence : (B ↔ Y) ∧ (Y ↔ U.{u}) ∧ (B ↔ U.{u}) :=
  ⟨Numerical.B_iff_Y, Y_iff_U, Numerical.B_iff_Y.trans Y_iff_U⟩

end InvariantsUniversality.Chapter8.YuRawCone8114
