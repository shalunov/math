module
public import SKCloneExactMeasureBoundary

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace SK

/-- The source's exact Brownian bridge no-escape test, with literal
    variance β²(q−s) and the unmodified normalizer 1/Z_s(y). A
    positive bridge coefficient is extracted from the alpha measure
    (including the final atom); only its weighted time moment is
    needed. This consumes the physical bridge/Laplace identity and
    the terminal bounds, not an abstract q≤s premise. -/
theorem clone_bridge_excludes_positive_radius_gap
    {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure T) [IsFiniteMeasure ν]
    {Γ β s q u y Z C₀ L : ℝ} (hΓ : 0<Γ) (hβ : 0<β) (hZ : 0<Z) (hC : 0≤C₀)
    {F : History 1→ℝ} (hF : Measurable F)
    {w : T→ℝ} (hw : ∀ t,0≤w t) (hwi : Integrable w ν) (hweight : 0<∫ t,w t ∂ν)
    (B : Ω→T→ℝ) (g : T→ℝ→ℝ)
    (hB : ∀ ω,Integrable (fun t=>|B ω t|) ν)
    (hgn : ∀ t z,0≤g t z) (hg : ∀ t z,|z|-L≤g t z)
    (hI : ∀ z ω,Integrable (fun t=>g t (B ω t+w t*z)) ν)
    (hMeas : ∀ z,AEStronglyMeasurable (fun ω=>Real.exp (-bridgeTerminalScore ν w B g z ω)) μ)
    (he :
      (fun m=>∫ z,Real.exp (m*z) ∂(gaussianReal u (Real.toNNReal (β^2*(q-s)))).withDensity
        (fun z=>ENNReal.ofReal (C₀*(∫ ω,Real.exp (-bridgeTerminalScore ν w B g z ω) ∂μ)))) =ᵐ[cloneMeanTilt Γ β F]
      (fun m=>Z⁻¹*Real.exp (y*m+(β^2*(q-s))*m^2/2))) : q≤s := by
  by_contra hqs
  have hv : 0<β^2*(q-s) := mul_pos (sq_pos_of_pos hβ) (sub_pos.mpr (lt_of_not_ge hqs))
  let f (z : ℝ) := C₀*(∫ ω,Real.exp (-bridgeTerminalScore ν w B g z ω) ∂μ)
  have hf (z : ℝ) : f z≤C₀ := by
    have h0 (ω : Ω) : 0≤bridgeTerminalScore ν w B g z ω :=
      integral_nonneg (fun t=>hgn _ _)
    have hin : Integrable (fun ω=>Real.exp (-bridgeTerminalScore ν w B g z ω)) μ :=
      (integrable_const (1:ℝ)).mono' (hMeas z) (Eventually.of_forall fun ω=>by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
        exact neg_nonpos.mpr (h0 ω))
    have hb : (∫ ω,Real.exp (-bridgeTerminalScore ν w B g z ω) ∂μ)≤1 := by
      calc
        _ ≤ ∫ _ : Ω,(1:ℝ) ∂μ := integral_mono hin (integrable_const _) (fun ω=>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 ω)))
        _ = _ := by simp
    unfold f
    calc
      _ ≤ C₀*1 := mul_le_mul_of_nonneg_left hb hC
      _ = _ := mul_one _
  have htail := clone_bridge_two_tails μ ν hw hwi hweight B g L C₀ hB hgn hg hI hMeas
  have hv' : Real.toNNReal (β^2*(q-s))≠0 := (Real.toNNReal_pos.mpr hv).ne'
  have he' :
      (fun m=>∫ z,Real.exp (m*z) ∂(gaussianReal u (Real.toNNReal (β^2*(q-s)))).withDensity
        (fun z=>ENNReal.ofReal (f z))) =ᵐ[cloneMeanTilt Γ β F]
      (fun m=>Z⁻¹*Real.exp (y*m+((Real.toNNReal (β^2*(q-s)):ℝ≥0):ℝ)*m^2/2)) := by
    simpa only [Real.coe_toNNReal _ hv.le] using he
  exact clone_original_ae_laplace_no_escape hΓ hβ hv' (inv_pos.mpr hZ) hF hf htail.1 htail.2 he'

end SK
end
end
#print axioms SK.clone_bridge_excludes_positive_radius_gap
