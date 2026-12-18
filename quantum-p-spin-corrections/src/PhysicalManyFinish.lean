module

public import PhysicalManyActual
public import PhysicalGradedLimit
public import PhysicalCommonRotate
public import PhysicalSymmetric
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Cut
variable {n : ℕ}

/-- Exact unrestricted-jump M-block trace, at the actual original Hamiltonian and fixed
    finite n/disorder. Here M=m+1 and only the entire periodic trace closes. -/
theorem actual_many_trace (p : ℕ) (V : Spin n → ℝ) {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ : 0 ≤ δ) (α η : ℝ) (m : ℕ) :
    (∫ ω in frozenManyEvent p δ α η m,
        Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ) =
      ((physicalOpenKernel p V Γ δ α η)^(m+1)).trace / (2:ℝ)^n := by
  have h₁ := masked_original_cap_limit V (L:=((m:ℝ)+1)*δ)
    (by positivity) hΓ (frozenMany_meas (n:=n) p δ α η m)
  have h₂ := (graded_chain_trace_limit (n:=n) (m+1) p V hΓ hδ α η).div_const ((2:ℝ)^n)
  simp_rw [original_many_capped_trace p V hΓ hδ α η m] at h₁
  exact tendsto_nhds_unique h₁ h₂

/-- The exact fixed-disorder step from half-good common rotations to the actual kernel power.
    The supplied pathwise half-rotations estimate is the independent geometric premise. -/
theorem actual_many_weighted_half (p : ℕ) (V : Spin n → ℝ) {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ : 0 ≤ δ) (α η : ℝ) (m : ℕ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ r ∂ν, r ∈ Set.Icc 0 (((m:ℝ)+1)*δ))
    {G : Set (Paths n)} (hG : MeasurableSet G)
    (hcut : ∀ ω ∈ G, 1 ≤ 2*ν {r | rotateTogether (((m:ℝ)+1)*δ) r ω ∈ frozenManyEvent p δ α η m}) :
    (∫ ω in G, Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ) ≤
      2*((physicalOpenKernel p V Γ δ α η)^(m+1)).trace / (2:ℝ)^n := by
  let T := ((m:ℝ)+1)*δ
  let f := fun ω => Real.exp (actionV T V ω)
  let μ := bareN n T Γ
  let B := frozenManyEvent (n:=n) p δ α η m
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hf : Integrable f μ := reward_integrableV V hT hΓ
  have hr : 0 ≤ ∫ ω in B, f ω ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hh := physical_common_rotation_half V hT hΓ hν hG (frozenMany_meas (n:=n) p δ α η m) hcut
  change (∫⁻ ω in G, ENNReal.ofReal (f ω) ∂μ) ≤ 2*(∫⁻ ω in B, ENNReal.ofReal (f ω) ∂μ) at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
  have hp := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ)≤2) hr)).mp hh
  change (∫ ω in G, f ω ∂μ) ≤ _
  have he : (∫ ω in B, f ω ∂μ) =
       ((physicalOpenKernel p V Γ δ α η)^(m+1)).trace / (2:ℝ)^n :=
     actual_many_trace p V hΓ hδ α η m
  rw [he] at hp
  simpa [mul_div_assoc] using hp

#print axioms actual_many_trace
#print axioms actual_many_weighted_half
end Paper3.OpenGlue

