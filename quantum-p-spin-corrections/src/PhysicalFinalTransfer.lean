module

public import PhysicalManyFinish
public import ColdAssembly
@[expose] public section

noncomputable section
open MeasureTheory Matrix
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Cut
variable {n : ℕ}

theorem physical_frozen_two_transfer (p : ℕ) (V : Spin n → ℝ) {Γ δ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ : 0 ≤ δ) (α η : ℝ) (m : ℕ) (hm : 2 ≤ m+1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ r ∂ν, r ∈ Set.Icc 0 (((m:ℝ)+1)*δ))
    {G E : Set (Paths n)} (hG : MeasurableSet G) (hE : MeasurableSet E)
    (hcut : ∀ ω ∈ G, 1 ≤ 2*ν {r | rotateTogether (((m:ℝ)+1)*δ) r ω ∈ frozenManyEvent p δ α η m})
    (hjoin : frozenManyEvent p δ α η 1 ⊆ E) :
    (∫ ω in G, Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ) ≤
      2*(2:ℝ)^((n:ℝ)*(((m+1:ℕ):ℝ)/2-1)) *
        (∫ ω in E, Real.exp (actionV (2*δ) V ω) ∂bareN n (2*δ) Γ)^(((m+1:ℕ):ℝ)/2) := by
  let K := physicalOpenKernel p V Γ δ α η
  let F := ∫ ω in G, Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ
  let W := ∫ ω in E, Real.exp (actionV (2*δ) V ω) ∂bareN n (2*δ) Γ
  have hK : K.IsHermitian := physicalOpenKernel_hermitian p V hδ Γ α η
  have hF : (2:ℝ)^n*F ≤ 2*(K^(m+1)).trace := by
    have he := actual_many_weighted_half p V hΓ hδ α η m hν hG hcut
    exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp he)
  have hW : 0 ≤ W := integral_nonneg fun _ => (Real.exp_pos _).le
  have hwarm : (K^2).trace/(2:ℝ)^n ≤ W := by
    have he := (actual_many_trace p V hΓ hδ α η 1).symm
    rw [he]
    norm_num
    exact setIntegral_mono_set (reward_integrableV V (by positivity) hΓ).integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ hjoin)
  have hshort : (K^2).trace ≤ (2:ℝ)^n * W :=
    ((div_le_iff₀ (by positivity)).mp hwarm).trans_eq (mul_comm _ _)
  exact FrozenUpper.trace_join hK hm hW hF hshort

#print axioms physical_frozen_two_transfer
end Paper3.OpenGlue

