module

public import SKCutoffWardMomentConvergence

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped Topology ENNReal

/-- Exact coefficient assembly in equation sklt-ward. The finite bare
oscillator moment Mb is deliberately distinct from the actual spin M;
the checked finite-mode operator fifth sum and physical cubic bound are
the only dynamical inputs. -/
theorem original_fifth_bound_of_exact_cubic
    (Γ M Mb Q T K₀ χ C m₅ : ℝ) (hQ : 0≤Q) (hT : 0≤T)
    (hK₀ : K₀≤1) (hχ : χ≤1)
    (hF : 2*m₅=16*Γ^4*M+16*Γ^2*Mb+128*Γ^4*Q-64*Γ^2*C)
    (hC : -C≤3*K₀*Q+χ*T) :
    2*m₅≤16*Γ^4*M+16*Γ^2*Mb+(128*Γ^4+192*Γ^2)*Q+64*Γ^2*T := by
  have hk := mul_le_mul_of_nonneg_right hK₀ hQ
  have ht := mul_le_mul_of_nonneg_right hχ hT
  have h : -C≤3*Q+T := by linarith
  nlinarith only [hF,mul_le_mul_of_nonneg_left h (show 0≤64*Γ^2 by positivity)]

/-- Ordinary liminf transfer for the fifth moment. No equality of fifth
moments under weak convergence and no sixth-moment input are asserted. -/
theorem original_fifth_portmanteau_with_converging_bound
    {ν : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hWeak : Tendsto ν atTop (𝓝 μ))
    (B : ℕ→ℝ) (b : ℝ) (hB : Tendsto B atTop (𝓝 b))
    (hCut : ∀ n,(∫⁻ w,ENNReal.ofReal (|w|^5) ∂(ν n : Measure ℝ))≤ENNReal.ofReal (B n)) :
    (∫⁻ w,ENNReal.ofReal (|w|^5) ∂(μ : Measure ℝ))≤ENNReal.ofReal b := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB
  calc
    _ ≤ liminf (fun n=>(∫⁻ w,ENNReal.ofReal (|w|^5) ∂(ν n : Measure ℝ))) atTop :=
      lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
        (show Continuous (fun w : ℝ=>|w|^5) by fun_prop)
        (fun w=>pow_nonneg (abs_nonneg _) _)
        (fun _ hGo=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hGo)
    _ ≤ liminf (fun n=>ENNReal.ofReal (B n)) atTop :=
      liminf_le_liminf (Eventually.of_forall hCut)
    _ = _ := h.liminf_eq

theorem original_fifth_printed_canonical_of_cutoff
    {ν : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hWeak : Tendsto ν atTop (𝓝 μ)) (Γ : ℝ)
    (M Mb Q T : ℕ→ℝ) (m q t : ℝ)
    (hM : Tendsto M atTop (𝓝 m)) (hMb : Tendsto Mb atTop (𝓝 m))
    (hQ : Tendsto Q atTop (𝓝 q)) (hT : Tendsto T atTop (𝓝 t))
    (hCut : ∀ n,(∫⁻ w,ENNReal.ofReal (|w|^5) ∂(ν n : Measure ℝ))≤
      ENNReal.ofReal ((16*Γ^4*M n+16*Γ^2*Mb n+(128*Γ^4+192*Γ^2)*Q n+64*Γ^2*T n)/2)) :
    (∫⁻ w,ENNReal.ofReal (|w|^5) ∂(μ : Measure ℝ))≤
      ENNReal.ofReal (((16*Γ^4+16*Γ^2)*m+(128*Γ^4+192*Γ^2)*q+64*Γ^2*t)/2) := by
  apply original_fifth_portmanteau_with_converging_bound hWeak _ _ _ hCut
  have h := (((hM.const_mul (16*Γ^4)).add (hMb.const_mul (16*Γ^2))).add
    (hQ.const_mul (128*Γ^4+192*Γ^2))).add (hT.const_mul (64*Γ^2))
  have he := h.div_const 2
  convert he using 2
  ring

end SKFock

#print axioms SKFock.original_fifth_bound_of_exact_cubic
#print axioms SKFock.original_fifth_printed_canonical_of_cutoff
