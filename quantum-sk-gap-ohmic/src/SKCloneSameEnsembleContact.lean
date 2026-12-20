module
public import SKCloneNativeActualMeanLaws

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

local instance : CompactSpace CloneMeanInterval := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : MeasurableSpace CloneMeanLaw := borel _
local instance : BorelSpace CloneMeanLaw := ⟨rfl⟩

variable {Γ β : ℝ} {hβ : 0<β}
variable {ν : ProbabilityMeasure CloneRetained}

/-- Actual continuation and actual thermal counterpart on the same
physical site, from exactly the two limits of its literal hitAverage.
The final equality concerns the entire real temporal-mean measure,
not just separate one-spin first or second moments. -/
theorem clone_same_ensemble_mean_contact (hΓ : 0≤Γ)
    {x : CloneRetained} {j : ℕ} {τ σ : ProbabilityMeasure ℝ}
    {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
    (hPhysical : ∀ (d : ℕ),0<d→∀ (m : ℕ) (word : Fin m→Fin d) (b : Bool),
        Tendsto (fun n=>hitAverage hβ ν j word b n x) atTop
          (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂σ.toMeasure)))
    (hThermal : cloneSharedThermalTrial Γ hβ ν x j τ) :
    ∀ᵐ u ∂σ.toMeasure, ∃ y,
      (L u).map (timeMean β (0:Fin 1)) =
        (thermalTilt Γ hβ (x.1 (j,j)) (cloneActualDualRadius hβ x j) y).map (timeMean β (0:Fin 1)) := by
  let D := x.1 (j,j)
  let s := cloneActualDualRadius hβ x j
  let P := cloneActualContinuationMean β L
  let Q := cloneActualThermalMean hΓ hβ D s
  have hP : Measurable P := clone_actual_continuation_mean_measurable β L
  have hQ : Continuous Q := clone_actual_thermal_mean_continuous hΓ hβ D s
  have hT (p : ℕ) (y : ℝ) : cloneMomentObservable p (Q y)=
      ∫ t,(timeMean β (0:Fin 1) t)^p ∂thermalTilt Γ hβ D s y := by
    change cloneMomentObservable p (cloneActualMeanLaw β (cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) s y))=_
    rw [clone_actual_mean_law_powers,clone_actual_thermal_kernel_eq]
  have hM := clone_native_random_mean_map_of_mixed_powers P Q hP hQ.measurable σ τ (by
    intro d hd w
    simp only [P,cloneActualContinuationMean,clone_actual_mean_law_powers,hT]
    exact clone_same_original_hits_mixed_powers hPhysical hThermal d hd w)
  filter_upwards [clone_actual_forward_mean_in_thermal_range P Q hP hQ σ τ hM] with u hu
  obtain ⟨y,he⟩ := hu
  refine ⟨y,?_⟩
  let f := cloneActualMeanCoordinate β
  let v : CloneMeanInterval→ℝ := Subtype.val
  have hh := congrArg (fun U : CloneMeanLaw=>U.toMeasure.map v) he
  change ((L u).map f).map v =
    ((cloneOriginalTerminalKernel hΓ hβ ((β^2/2) • D) s y).map f).map v at hh
  have hf : Measurable f := clone_actual_mean_coordinate_measurable β
  have hv : Measurable v := measurable_subtype_coe
  rw [Measure.map_map hv hf,Measure.map_map hv hf,clone_actual_thermal_kernel_eq] at hh
  exact hh

end SK
end
end
#print axioms SK.clone_same_ensemble_mean_contact
