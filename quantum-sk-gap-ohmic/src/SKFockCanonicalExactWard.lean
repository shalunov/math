module

public import SKFockCutoffWardWeakExact
public import SKColdPicardMarkedCanonical

@[expose] public section

noncomputable section
open Filter MeasureTheory Set Marked
open scoped ENNReal Topology Classical

namespace SKCold

/-- Stronger physical spectral step, retaining the exact Ward value on the
same cutoff weak cluster. It consumes the existing marked Gibbs gate,
rather than claiming that the original ring/trace identification is analytic. -/
theorem physicalPicard_exactWard_step_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (input : PhysicalPicardSpectrum Γ K.val) (hI : Integrable K.val)
    (hStrict : (∫ x,K.val x)<Γ) (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    ∃ s : PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ K).val,
      (∫⁻ w, ENNReal.ofReal (w^2) ∂(s.law : Measure ℝ))=ENNReal.ofReal (4*Γ^2) := by
  let σ : ProbabilityMeasure ℝ := input.law
  have hp : ∀ᵐ w ∂(σ : Measure ℝ),0<w := input.positive_of_integrable hI
  have hMass : (σ : Measure ℝ).real univ=1 := probReal_univ
  obtain ⟨hχ,hId⟩ := input.susceptibility hI
  have hs : (∫ w,2/w ∂(σ : Measure ℝ))<Γ := by rw [←hId]; exact hStrict
  let J (n : ℕ) := SKFock.canonicalCutoffColdBath (σ : Measure ℝ) hp hMass n
  have hL (n : ℕ) (t : ℝ) : (J n).val t≤K.val t :=
    (SKFock.bareTime_le_line (σ : Measure ℝ) n t hp).trans_eq (input.lag t).symm
  have hN (n : ℕ) (t : ℝ) : 0≤(J n).val t := SKFock.bareTime_nonneg (σ : Measure ℝ) n t
  obtain ⟨e,he,hU⟩ := SKFock.bareTime_global_uniform_bound (σ : Measure ℝ) hp hχ
  have hLim (t : ℝ) : Tendsto (fun n=>(J n).val t) atTop (𝓝 (K.val t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm,input.lag t]
    exact (hU n t).trans_lt hn
  have hPacket (n : ℕ) : ∃ b : SKFock.CutoffGround (σ : Measure ℝ) Γ n,
      ∀ β>0,∀ t, 0 < abs t → abs t < β/2 →
        physicalCyclicResponse μ β (SKFock.bareTime (σ : Measure ℝ) n) t = b.gibbsSpinLag β t :=
    hFK σ n ⟨hp,hχ,hs⟩
  choose b htrace using hPacket
  have hEq (n : ℕ) (t : ℝ) : (physicalFreeLineUpdate μ (J n)).val t=(b n).gibbsMixLag t := by
    by_cases h0 : t=0
    · subst t
      let _ : IsProbabilityMeasure (b n).gibbsMixLaw := (b n).gibbsMixLaw_probability
      rw [physicalFreeLineUpdate_at_zero]
      simp only [SKFock.CutoffGround.gibbsMixLag,Passive.line,abs_zero,mul_zero,
        Real.exp_zero,integral_const,probReal_univ,smul_eq_mul,mul_one]
    · obtain ⟨hc,hi,he,hp',hm,hS⟩ :=
        SKFock.canonicalCutoffColdBath_exact (σ : Measure ℝ) hp hMass hχ Γ hs n
      have hA := physicalFixedBath_circle_to_line prior hΓ (J n) hc hi he hp' hm hS t
      apply tendsto_nhds_unique hA
      refine ((b n).gibbsSpinLag_tendsto t).congr' ?_
      filter_upwards [eventually_gt_atTop (2*|t|)] with β hβ
      have hpos : 0 < abs t := abs_pos.mpr h0
      exact (htrace n β (by linarith) t hpos (by linarith)).symm
  let selector (n : ℕ) : PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ (J n)).val :=
    ⟨(b n).gibbsMixProbability,(b n).gibbsMixLaw_nonnegative_support,(b n).gibbsMixLaw_ward_exact.le,hEq n⟩
  obtain ⟨s,φ,_,hWeak⟩ := physicalPicardSpectrum_of_pointwise_limit selector
    (physicalFreeLineUpdate_tendsto_of_lower_bath prior hΓ K J hN hL hLim)
  have hw : Tendsto (fun j => (b (φ j)).gibbsMixProbability) atTop (𝓝 s.law) := hWeak
  exact ⟨s,SKFock.original_cutoff_weak_second_ward_exact (σ : Measure ℝ) hp hχ b φ hw s.ward⟩

/-- One step at the *already identified* least fixed point restores the
exact second moment. There is no additional moment limit across Picard
index and no need to strengthen every iterate. -/
theorem physicalCanonical_exactWard_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ)
    (input : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val)
    (hI : Integrable (physicalLineLeast μ).val)
    (hCap : (∫ x,(physicalLineLeast μ).val x)≤1)
    (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val,
      (∫⁻ w, ENNReal.ofReal (w^2) ∂(s.law : Measure ℝ))=ENNReal.ofReal (4*Γ^2) := by
  have hg : 0<Γ := zero_lt_one.trans hΓ
  have h := physicalPicard_exactWard_step_of_marked_fock prior hg
    (physicalLineLeast μ) input hI (hCap.trans_lt hΓ) hFK
  have hFix := funext (physicalLineLeast_fixed prior hg)
  rwa [hFix] at h

end SKCold
end

#print axioms SKCold.physicalPicard_exactWard_step_of_marked_fock
#print axioms SKCold.physicalCanonical_exactWard_of_marked_fock
