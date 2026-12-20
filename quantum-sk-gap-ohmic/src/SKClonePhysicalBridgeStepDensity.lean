module
public import SKClonePhysicalBridgeGridMass
public import SKClonePass12ForwardMatch
public import SKTBackward

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

/-- Exact physical Gaussian at the variance of a single literal
heat increment. This includes r=0. -/
theorem clone_physical_bridge_affine_normal (x r : ℝ) :
    MeasurePreserving (fun z=>x+r*z) (gaussianReal 0 1) (gaussianReal x (Real.toNNReal (r^2))) := by
  refine ⟨by fun_prop,?_⟩
  rw [show (fun z : ℝ=>x+r*z)=(fun z=>x+z) ∘ (fun z=>r*z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul,gaussianReal_map_const_add]
  simp
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  rfl

/-- Literal Pass12 scalar heat transition relative to its *own*
unchanged-variance Gaussian. The exact normalizer is the next
backward value, including at zero mass. -/
theorem clone_physical_bridge_step_density {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (r a x : ℝ) :
    spatialLaw F a r x =
      (gaussianReal x (Real.toNNReal (r^2))).withDensity
        (fun y=>ENNReal.ofReal (Real.exp (a*(F y-massStep a r F x)))) := by
  rw [← clone_pass12_spatial_kernel_exact hF a r x]
  change (((gaussianReal 0 1).tilted (fun z=>a*F (x+r*z))).map (fun z=>x+r*z)) = _
  have hMeas : Measurable (fun z=>a*F z) := measurable_const.mul hF.1
  have h := clone_physical_bridge_affine_normal x r
  rw [clone_tilted_crop_map h hMeas]
  unfold Measure.tilted
  congr 1
  funext y
  have hh : (∫ z,Real.exp (a*F z) ∂gaussianReal x (Real.toNNReal (r^2))) =
      ∫ z,Real.exp (a*F (x+r*z)) ∂gaussianReal 0 1 := by
    rw [← h.map_eq,integral_map h.measurable.aemeasurable hMeas.exp.aestronglyMeasurable]
  rw [hh,log_draw_mgf (heat_light_one hF r x) a,← Real.exp_sub]
  congr 2
  rw [draw_heat hF.1 a r x]
  ring

end SK
end
end
#print axioms SK.clone_physical_bridge_affine_normal
#print axioms SK.clone_physical_bridge_step_density
