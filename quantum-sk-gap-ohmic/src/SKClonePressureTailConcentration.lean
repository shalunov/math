module
public import SKClonePressureToMomentTail
public import SKCloneRetainedStatic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

theorem clone_squared_markov {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω→ℝ} (hf : MemLp f 2 μ)
    {v τ : ℝ} (hτ : 0<τ) (hv : (∫ g,(f g)^2 ∂μ)≤v) :
    μ.real {g | τ≤|f g|}≤v/τ^2 := by
  have hI := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun g=>sq_nonneg (f g)) hI (τ^2)
  rw [le_div_iff₀' (by positivity : 0<τ^2)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
    (sq_nonneg τ)).trans (h.trans hv)
  intro g hg
  exact (pow_le_pow_left₀ hτ.le (show τ≤|f g| from hg) 2).trans_eq (sq_abs _)

variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β θ : ℝ}

/-- For a null free-prior window the original selected replica mass
vanishes at each fixed disorder, exactly. -/
theorem clone_restricted_actual_null (hΓ : 0≤Γ) (hβ : 0<β) (g : Sample n)
    {A : Set (R→History n)} (hA : cloneFreeGroup n R Γ β A=0) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β) A=0 := by
  rw [clone_actual_group_density hΓ hβ g]
  exact (withDensity_absolutelyContinuous _ _ : (cloneFreeGroup n R Γ β).withDensity _ ≪ _)
    hA

theorem clone_restricted_pressure_chebyshev (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R) {τ : ℝ} (hτ : 0<τ)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let f := cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r
    (disorder n).real {g | τ≤|f g-∫ x,f x ∂disorder n|} ≤
      (Fintype.card R:ℝ)^2*β^2/(n:ℝ)/τ^2 := by
  intro f
  have hf : MemLp f 2 (disorder n) := clone_restricted_sample_ltwo hΓ hβ hn D ε θ r hE
  exact clone_squared_markov (hf.sub (memLp_const _)) hτ
    (clone_restricted_pressure_variance hΓ hβ hn D ε θ r hE)

end SK
end
end
#print axioms SK.clone_squared_markov
#print axioms SK.clone_restricted_actual_null
#print axioms SK.clone_restricted_pressure_chebyshev
