import FirstJump.Estimates.Joint
import PrintedRawDyadicLotteryI844

/-! Apply the existing monograph cylinder mass theorem to the finite tables. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

open InvariantsUniversality.Chapter8.ClassHitTests (originalFairPrefix844)

theorem prefix_mass : PrefixMass := by
  intro k a
  have e : {r : Tape | bits k r = a} = {r | ∀ i : Fin k, r i.val = a i} := by
    ext r
    exact funext_iff
  rw [e]
  exact originalFairPrefix844 k a

end FirstJump.Estimates
