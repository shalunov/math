import FirstJump.Internal.Estimates

/-! Standalone client for the actual f6845389 EstimateReceiver. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted FirstJump.Internal.Estimates
open FirstJump.ModelRecovery FirstJump.CompactInternal
open FirstJump.Majorants.Internal.L2 (grid selected_event)
open FirstJump.Scalar.Internal (transform)
noncomputable section
namespace FirstJump.EstimatesCheck
universe u
variable {M : Model.{u}} {F : Real M → M.obj} {d : N M}
    {β C f τ μ : Real M → Real M} {E : Real M}

example (ad : AD M) (h : Selection F E d f β C τ μ) :
    ∃ K : RecoveryInternal.Cuts M, RecoveryInternal.Defined K ∧
      RecoveryInternal.OpenCuts K ∧
      ∀ x z, MartinLof x z → ∀ X k, ∃ i,
        Covers K i x z (Cyl X k) (Cyl (sample (hi d)) (lo (hi d)))
          (target (grid (tables C) (chartRow d)) (selected_event β C d) transform x z) ∧
        Separates K i x z (fun r => transform r z) := by
  obtain ⟨K,dg,op,lower,out,sep⟩ := for_receiver ad h
  exact ⟨K,dg,op,EstimateReceiver.to_cuts lower out sep⟩

#check @FirstJump.Internal.Estimates.for_receiver
#check @FirstJump.Internal.Estimates.coded_receiver
#print axioms FirstJump.Internal.Estimates.for_receiver
#print axioms FirstJump.Internal.Estimates.coded_receiver
end FirstJump.EstimatesCheck
