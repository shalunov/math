module
public import SKCloneNativeRandomMeanJoin
public import SKCloneTerminalPowerLipschitz
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

local instance : CompactSpace CloneMeanInterval := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : MeasurableSpace CloneMeanLaw := borel _
local instance : BorelSpace CloneMeanLaw := ⟨rfl⟩

variable {Γ β : ℝ} {hΓ : 0≤Γ} {hβ : 0<β}

def cloneActualMeanCoordinate (β : ℝ) (p : History 1) : CloneMeanInterval :=
  ⟨timeMean β (0:Fin 1) p,abs_le.mp (mean_abs β (0:Fin 1) p)⟩

theorem clone_actual_mean_coordinate_measurable (β : ℝ) :
    Measurable (cloneActualMeanCoordinate β) :=
  (mean_tame β (0:Fin 1)).1.subtype_mk

def cloneActualMeanLaw (β : ℝ) (μ : Measure (History 1)) [IsProbabilityMeasure μ] : CloneMeanLaw :=
  ⟨μ.map (cloneActualMeanCoordinate β),
    ((Measure.isProbabilityMeasure_map_iff (clone_actual_mean_coordinate_measurable β).aemeasurable).2 inferInstance)⟩

theorem clone_actual_mean_law_powers (β : ℝ) (μ : Measure (History 1)) [IsProbabilityMeasure μ] (p : ℕ) :
    cloneMomentObservable p (cloneActualMeanLaw β μ) =
      ∫ x,(timeMean β (0:Fin 1) x)^p ∂μ := by
  change (∫ x : CloneMeanInterval,(x:ℝ)^p ∂μ.map (cloneActualMeanCoordinate β))=_
  rw [integral_map (clone_actual_mean_coordinate_measurable β).aemeasurable
    (measurable_subtype_coe.pow_const p).aestronglyMeasurable]
  rfl

def cloneActualMeanCoordinates (μ : CloneMeanLaw) (p : ℕ) : ℝ := cloneMomentObservable p μ

theorem clone_actual_mean_coordinates_embedding :
    Topology.IsClosedEmbedding cloneActualMeanCoordinates := by
  apply Continuous.isClosedEmbedding
  · exact continuous_pi (fun p=>(cloneMomentObservable p).continuous)
  · intro μ ν h
    apply clone_mean_law_from_powers
    intro p
    exact congrFun h p

def cloneActualContinuationMean (β : ℝ) (K : Kernel ℝ (History 1)) [IsMarkovKernel K] (y : ℝ) :
    CloneMeanLaw :=
  @cloneActualMeanLaw β (K y) inferInstance

theorem clone_actual_continuation_mean_measurable (β : ℝ) (K : Kernel ℝ (History 1))
    [IsMarkovKernel K] : Measurable (cloneActualContinuationMean β K) := by
  apply clone_actual_mean_coordinates_embedding.measurableEmbedding.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro n
  have h := (mean_tame β (0:Fin 1)).1.pow_const n
  simpa only [Function.comp_apply,cloneActualMeanCoordinates,cloneActualContinuationMean,
    clone_actual_mean_law_powers] using
    (h.stronglyMeasurable.integral_kernel (κ:=K)).measurable

/-- The terminal kernel is the very same normalized single-ring
thermal prior used by the Pro restored branch. -/
theorem clone_actual_thermal_kernel_eq (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) (s y : ℝ) :
    cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) s y = thermalTilt Γ hβ D s y := by
  change (freeLoops 1 Γ β).tilted (ScalarCascade.cloneTerminalAction
    (timeMean β (0:Fin 1)) (localMark β ((β^2/2) • D)) (β^2*s) y) = _
  unfold thermalTilt
  congr 1
  funext p
  have h : inner ℝ (probeMark hβ 0) (Qblock β p) = timeMean β 0 p * timeMean β 0 p :=
    static_unit hβ p p
  simp only [ScalarCascade.cloneTerminalAction,localMark,inner_sub_left,real_inner_smul_left,
    h]
  ring

def cloneActualThermalMean (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) (s : ℝ) : ℝ→CloneMeanLaw :=
  cloneActualContinuationMean β (cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) s)

theorem clone_actual_thermal_mean_continuous (hΓ : 0≤Γ) (hβ : 0<β) (D : Kern) (s : ℝ) :
    Continuous (cloneActualThermalMean hΓ hβ D s) := by
  apply clone_actual_mean_coordinates_embedding.isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro n
  simpa only [Function.comp_apply,cloneActualMeanCoordinates,cloneActualThermalMean,
    cloneActualContinuationMean,clone_actual_mean_law_powers] using
    (clone_original_terminal_powers_lipschitz hΓ hβ ((β^2/2) • D) s n).continuous

end SK
end
end
#print axioms SK.clone_actual_mean_coordinate_measurable
#print axioms SK.clone_actual_mean_law_powers
#print axioms SK.clone_actual_mean_coordinates_embedding
#print axioms SK.clone_actual_continuation_mean_measurable
#print axioms SK.clone_actual_thermal_kernel_eq
#print axioms SK.clone_actual_thermal_mean_continuous
