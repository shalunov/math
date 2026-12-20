module
public import SKCloneActualGaussianForward
public import SKCloneTiltDrawSandwich
public import SKFSpatialKernel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

/-- The forward kernel in the exact Pass12 replay is the same
normalized Gaussian transition already obtained from the physical
group endpoint, including mass zero and signed real bias. -/
theorem clone_pass12_spatial_kernel_exact {F : ℝ→ℝ} {C : ℝ} (h : controlledLog C F)
    (m r x : ℝ) :
    cloneScalarGaussianStep F h.1 m r x = spatialLaw F m r x := by
  unfold spatialLaw heatDraw
  change ((gaussianReal 0 1).tilted (fun z=>m*F (x+r*z))).map (fun z=>x+r*z) =
    (logTilt (gaussianReal 0 1) m (fun z=>F (x+r*z))).map (fun z=>x+r*z)
  rw [clone_logTilt_exact_actual (heat_light_one h r x) m]

end SK
end
end
#print axioms SK.clone_pass12_spatial_kernel_exact
