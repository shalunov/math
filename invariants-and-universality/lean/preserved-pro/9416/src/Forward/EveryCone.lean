import Forward.Reflect

open Set Function MeasureTheory
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

local instance : MeasurableSpace (List Bool) := ⊤

theorem actualFreeTwoToArithmetic_on_every_native_cone (bkg : Tape) :
    ∃ f : FreeTwoNames → Tape, Measurable f ∧ (∀ x, physicalTapeReducesTo bkg (f x)) ∧
      ∀ x y, freeTwoShiftOrbit x y ↔ finiteJumpEq exactNativeJump (f x) (f y) := by
  obtain ⟨seed,hSeed,hSeparate⟩ := actual_reflection bkg
  let f := nativePaddedOrbitalTape bkg seed freeTwoFourMove
  refine ⟨f,nativePaddedOrbitalTape_measurable bkg seed _ hSeed freeTwoFourMove_measurable,
    nativePaddedOrbitalTape_on_cone bkg seed _,?_⟩
  exact finiteJump_reduction_from_neighbor_recovery_and_distinct_seed exactNativeJump
    (fun h => exactNativeJump_mono h) freeTwoShiftOrbit freeTwoShiftOrbit_equivalence
    freeTwoFourMove freeTwoShiftOrbit_actualReach f f
    (nativePaddedOrbitalTape_single_move_below_jump bkg seed freeTwoFourMove)
    (fun x => physicalTapeReducesTo_exactNativeJump (f x)) hSeparate

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualFreeTwoToArithmetic_on_every_native_cone
