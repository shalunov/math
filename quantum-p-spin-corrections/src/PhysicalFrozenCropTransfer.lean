module

public import PhysicalShorterCrop
public import PhysicalFinalTransfer
@[expose] public section

noncomputable section
open MeasureTheory Matrix
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Cut
variable {n : ℕ}

/-- The exact source shorter crop is now automatic; only the pathwise common-rotation
    count remains for the fixed-disorder block estimate. -/
theorem original_frozen_transfer_to_crop (hn : 0<n) (p : ℕ) (V : Spin n → ℝ)
    {Γ δ : ℝ} (hΓ : 0 ≤ Γ) (hδ : 0 < δ) (α η : ℝ) (hη : η ≤ 1) (m : ℕ) (hm : 2 ≤ m+1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ r ∂ν, r ∈ Set.Icc 0 (((m:ℝ)+1)*δ))
    {G : Set (Paths n)} (hG : MeasurableSet G)
    (hcut : ∀ ω ∈ G, 1 ≤ 2*ν {r | rotateTogether (((m:ℝ)+1)*δ) r ω ∈ frozenManyEvent p δ α η m}) :
    (∫ ω in G, Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ) ≤
      2*(2:ℝ)^((n:ℝ)*(((m+1:ℕ):ℝ)/2-1)) *
        (∫ ω in warmFeatureCrop p (2*δ) (2*α) (2*η-η^2),
           Real.exp (actionV (2*δ) V ω) ∂bareN n (2*δ) Γ)^(((m+1:ℕ):ℝ)/2) := by
  let K := physicalOpenKernel p V Γ δ α η
  let F := ∫ ω in G, Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ
  let W := ∫ ω in warmFeatureCrop p (2*δ) (2*α) (2*η-η^2),
      Real.exp (actionV (2*δ) V ω) ∂bareN n (2*δ) Γ
  have hK : K.IsHermitian := physicalOpenKernel_hermitian p V hδ.le Γ α η
  have hF : (2:ℝ)^n*F ≤ 2*(K^(m+1)).trace := by
    have he := actual_many_weighted_half p V hΓ hδ.le α η m hν hG hcut
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp he)
  have hW : 0 ≤ W := integral_nonneg fun _ => (Real.exp_pos _).le
  have hwarm : (K^2).trace/(2:ℝ)^n ≤ W := by
    have he := (actual_many_trace p V hΓ hδ.le α η 1).symm
    rw [he]
    norm_num
    exact setIntegral_mono_set (reward_integrableV V (by positivity) hΓ).integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (original_two_hits_shorter hn p hΓ hδ α η hη)
  have hshort : (K^2).trace ≤ (2:ℝ)^n * W :=
    ((div_le_iff₀ (by positivity)).mp hwarm).trans_eq (mul_comm _ _)
  exact FrozenUpper.trace_join hK hm hW hF hshort

#print axioms original_frozen_transfer_to_crop
end Paper3.OpenGlue

