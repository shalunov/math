module
public import SKCloneNativeActualMeanLaws
public import SKCloneBridgeNoEscape
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ}

def clonePhysicalMeanDyad (β : ℝ) (D : Kern) : History 1→ℝ :=
  localMark β ((β^2/2) • D)

def clonePhysicalMeanReference (Γ β : ℝ) (D : Kern) : Measure ℝ :=
  cloneMeanTilt Γ β (clonePhysicalMeanDyad β D)

def cloneThermalMeanPartition (Γ β : ℝ) (D : Kern) (s y : ℝ) :=
  ScalarCascade.terminalMass (freeLoops 1 Γ β) (timeMean β (0:Fin 1))
    (clonePhysicalMeanDyad β D) (β^2*s) y

theorem clone_physical_mean_reference_finite (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) :
    IsFiniteMeasure (clonePhysicalMeanReference Γ β D) := by
  have := free_prob hΓ hβ 1
  let A := clonePhysicalMeanDyad β D
  obtain ⟨B,hB⟩ := (local_tilt_tame β ((β^2/2) • D) 1).2
  have h : ∀ p,A p≤B := fun p=>(le_abs_self _).trans (hB p)
  let m := (freeLoops 1 Γ β).withDensity (fun p=>ENNReal.ofReal (Real.exp (A p)))
  have hle : m≤ENNReal.ofReal (Real.exp B) • freeLoops 1 Γ β := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun p=>ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h p)))
  let hc : IsFiniteMeasure (ENNReal.ofReal (Real.exp B) • freeLoops 1 Γ β) :=
    ⟨by simp [Measure.smul_apply,smul_eq_mul]⟩
  let hm : IsFiniteMeasure m := isFiniteMeasure_of_le _ hle
  exact Measure.isFiniteMeasure_map m _

theorem clone_thermal_mean_partition_pos (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) (s y : ℝ) :
    0<cloneThermalMeanPartition Γ β D s y := by
  have := free_prob hΓ hβ 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β ((β^2/2) • D) 1).2
  exact ScalarCascade.terminal_positive (mean_tame β (0:Fin 1)).1
    (local_tilt_tame β ((β^2/2) • D) 1).1 (mean_abs β (0:Fin 1)) hB (β^2*s) y

private theorem clone_map_density_of_read {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) {g : Ω→V} (hg : Measurable g) {f : V→ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g=(μ.map g).withDensity f := by
  ext1 U hU
  rw [Measure.map_apply hg hU,withDensity_apply _ (hg hU),withDensity_apply _ hU,
    setLIntegral_map hU hf hg]
  rfl

/-- Actual thermal law relative to the unnormalized dyad-only
temporal-mean measure; the constant path atoms are unchanged. -/
theorem clone_native_thermal_mean_density (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) (s y : ℝ) :
    (thermalTilt Γ hβ D s y).map (timeMean β (0:Fin 1)) =
      (clonePhysicalMeanReference Γ β D).withDensity
        (fun m=>ENNReal.ofReal (Real.exp (y*m-β^2*s*m^2/2)/cloneThermalMeanPartition Γ β D s y)) := by
  have := free_prob hΓ hβ 1
  let A := clonePhysicalMeanDyad β D
  let M := timeMean β (0:Fin 1)
  let Z := cloneThermalMeanPartition Γ β D s y
  let f := fun m : ℝ=>ENNReal.ofReal (Real.exp (y*m-β^2*s*m^2/2)/Z)
  have hM : Measurable M := (mean_tame β (0:Fin 1)).1
  have hA : Measurable A := (local_tilt_tame β ((β^2/2) • D) 1).1
  have hf : Measurable f := by unfold f; fun_prop
  have hZ := clone_thermal_mean_partition_pos hΓ hβ D s y
  let μ := freeLoops 1 Γ β
  rw [← clone_actual_thermal_kernel_eq hΓ hβ D s y]
  change (μ.tilted (ScalarCascade.cloneTerminalAction M A (β^2*s) y)).map M =
    ((μ.withDensity (fun p=>ENNReal.ofReal (Real.exp (A p)))).map M).withDensity f
  rw [← clone_map_density_of_read _ hM hf,← withDensity_mul _ hA.exp.ennreal_ofReal (hf.comp hM)]
  congr 1
  unfold Measure.tilted
  congr 1
  funext p
  change ENNReal.ofReal (Real.exp (y*M p+A p-(β^2*s)*(M p)^2/2)/Z) =
    ENNReal.ofReal (Real.exp (A p))*ENNReal.ofReal (Real.exp (y*M p-β^2*s*(M p)^2/2)/Z)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← mul_div_assoc,← Real.exp_add]
  congr 2
  ring

end SK
end
end
#print axioms SK.clone_physical_mean_reference_finite
#print axioms SK.clone_thermal_mean_partition_pos
#print axioms SK.clone_native_thermal_mean_density
