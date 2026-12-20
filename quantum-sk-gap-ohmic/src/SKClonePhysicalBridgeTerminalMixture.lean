module
public import SKClonePhysicalBridgeCutConvergence
public import SKCloneNativeThermalMeanDensity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ}

/-- The endpoint law divided by its *actual* one-loop terminal
partition. This is the exact finite measure whose bilateral
Laplace transform the original temporal mean reads. -/
def clonePhysicalInversePartitionLaw (law : Measure ℝ) (Γ β : ℝ) (D : Kern) (T : ℝ) : Measure ℝ :=
  law.withDensity (fun y=>ENNReal.ofReal
    (Real.exp (-printedScalarTerminal Γ β ((β^2/2) • D) T y)))

def clonePhysicalTiltedMeanRead (law : Measure ℝ) (Γ β : ℝ) (D : Kern) (T m : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β^2*T*m^2/2))*
    ∫⁻ y,ENNReal.ofReal (Real.exp (y*m)) ∂clonePhysicalInversePartitionLaw law Γ β D T

set_option maxHeartbeats 1400000 in
/-- Exact finite source bridge: once the actual heat endpoint is
recorded as law, mixing the true normalized terminal one-site path law
is precisely the Laplace-weighted temporal-mean pushforward. The
scalar density has the physical quadratic cutoff and divides by the
actual terminal partition, not a mass-normalized substitute. -/
theorem clone_physical_terminal_mixture_mean_density (hΓ : 0≤Γ) (hβ : 0<β)
    (law : Measure ℝ) [IsFiniteMeasure law] (D : Kern) (T : ℝ) :
    (law.bind (cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) T)).map (timeMean β (0:Fin 1)) =
      (clonePhysicalMeanReference Γ β D).withDensity (clonePhysicalTiltedMeanRead law Γ β D T) := by
  let μ := clonePhysicalMeanReference Γ β D
  let hμ : IsFiniteMeasure μ := clone_physical_mean_reference_finite hΓ hβ D
  let M := timeMean β (0:Fin 1)
  let K := cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) T
  let N := fun y=>ENNReal.ofReal (Real.exp (-printedScalarTerminal Γ β ((β^2/2) • D) T y))
  let E := fun m : ℝ=>ENNReal.ofReal (Real.exp (-β^2*T*m^2/2))
  let P := fun y m : ℝ=>ENNReal.ofReal (Real.exp (y*m))
  have hM : Measurable M := (mean_tame β (0:Fin 1)).1
  have hN : Measurable N := by
    have Q : Continuous (printedScalarTerminal Γ β ((β^2/2) • D) T) :=
      continuous_iff_continuousAt.mpr fun y=>(scalar_terminal_actual_mean hΓ hβ _ _ y).continuousAt
    exact Q.measurable.neg.exp.ennreal_ofReal
  have hE : Measurable E := by unfold E; fun_prop
  have hP : Measurable (Function.uncurry P) := by unfold P Function.uncurry; fun_prop
  ext1 U hU
  rw [Measure.map_apply hM hU,Measure.bind_apply (hM hU) (Kernel.aemeasurable K)]
  have eq (y : ℝ) : K y (M ⁻¹' U)=∫⁻ m in U,E m*(N y*P y m) ∂μ := by
    rw [← Measure.map_apply hM hU]
    unfold K
    rw [clone_actual_thermal_kernel_eq hΓ hβ,clone_native_thermal_mean_density hΓ hβ,withDensity_apply _ hU]
    apply lintegral_congr
    intro m
    unfold E N P
    have hZ := clone_thermal_mean_partition_pos hΓ hβ D T y
    have hEq : printedScalarTerminal Γ β ((β^2/2) • D) T y =
      Real.log (cloneThermalMeanPartition Γ β D T y) := rfl
    rw [hEq,Real.exp_neg,Real.exp_log hZ,← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_left_comm,← Real.exp_add]
    rw [div_eq_mul_inv,mul_comm]
    congr 2
    ring
  simp_rw [eq]
  have hJoint : Measurable (fun p : ℝ×ℝ=>E p.2*(N p.1*P p.1 p.2)) :=
    (hE.comp measurable_snd).mul ((hN.comp measurable_fst).mul hP)
  rw [lintegral_lintegral_swap hJoint.aemeasurable,withDensity_apply _ hU]
  apply lintegral_congr
  intro m
  change (∫⁻ y,E m*(N y*P y m) ∂law)=E m*
    ∫⁻ y,P y m ∂law.withDensity N
  have hPm : Measurable (fun y=>P y m) :=
    hP.comp (measurable_id.prodMk measurable_const)
  have hNP : Measurable (fun y=>N y*P y m) := hN.mul hPm
  calc
    _ = E m*(∫⁻ y,N y*P y m ∂law) := lintegral_const_mul _ hNP
    _ = _ := by rw [lintegral_withDensity_eq_lintegral_mul law hN hPm]; rfl

end SK
end
end
#print axioms SK.clone_physical_terminal_mixture_mean_density
