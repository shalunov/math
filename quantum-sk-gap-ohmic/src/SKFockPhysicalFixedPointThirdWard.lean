module

public import SKFockCutoffThirdLimitExact
public import SKFockCanonicalExactWard

@[expose] public section

noncomputable section
open Filter MeasureTheory Set Marked
open scoped ENNReal Topology Classical

namespace SKCold

/-- Exact first two claimed Ward conclusions of R102 eq. sklt-ward, on
an actual normalized spectral realization of any strictly subcritical
physical fixed point. The same literal marked Gibbs cutoff gate as in
the original Picard closure is the only new physical identification.
The third moment is uniformly integrable from the checked fourth cap;
the source fifth estimate is not used or asserted. -/
theorem physicalFixedPoint_second_third_ward_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (input : PhysicalPicardSpectrum Γ K.val) (hI : Integrable K.val)
    (hStrict : (∫ x,K.val x)<Γ)
    (hFix : ∀ t,(physicalFreeLineUpdate μ K).val t=K.val t)
    (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    ∃ s : PhysicalPicardSpectrum Γ K.val,
      (∫⁻ w, ENNReal.ofReal (w^2) ∂(s.law : Measure ℝ))=ENNReal.ofReal (4*Γ^2) ∧
      2*(∫ w, w^3 ∂(s.law : Measure ℝ)) =
        4*Γ^2*(2*∫ w, w ∂(s.law : Measure ℝ))+16*Γ^2*(∫ t, (K.val t)^2) := by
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
      ∀ β>0,∀ t, 0<abs t → abs t<β/2 →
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
      have hpos : 0<abs t := abs_pos.mpr h0
      exact (htrace n β (by linarith) t hpos (by linarith)).symm
  let selector (n : ℕ) : PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ (J n)).val :=
    ⟨(b n).gibbsMixProbability,(b n).gibbsMixLaw_nonnegative_support,(b n).gibbsMixLaw_ward_exact.le,hEq n⟩
  have hOriginal := physicalFreeLineUpdate_tendsto_of_lower_bath prior hΓ K J hN hL hLim
  obtain ⟨s,φ,hφ,hWeak⟩ := physicalPicardSpectrum_of_pointwise_limit selector hOriginal
  have hw : Tendsto (fun j => (b (φ j)).gibbsMixProbability) atTop (𝓝 s.law) := hWeak
  have hLag (t : ℝ) : Tendsto (fun j => (b (φ j)).gibbsMixLag t) atTop
      (𝓝 (Passive.line (s.law : Measure ℝ) t)) := by
    have h := (hOriginal t).comp hφ.tendsto_atTop
    rw [s.lag t] at h
    exact h.congr (fun j => hEq (φ j) t)
  have h₂ := SKFock.original_cutoff_weak_second_ward_exact (σ : Measure ℝ) hp hχ b φ hw s.ward
  have h₃ := SKFock.original_cutoff_weak_third_line_exact (σ : Measure ℝ) hp hχ hMass.le
    b φ hφ.tendsto_atTop hw hLag
  have hBare : Passive.line (σ : Measure ℝ)=K.val := (funext input.lag).symm
  have hOut (t : ℝ) : K.val t=Passive.line (s.law : Measure ℝ) t :=
    (hFix t).symm.trans (s.lag t)
  have hAbs (p : ℕ) : (∫ w, |w|^p ∂(s.law : Measure ℝ))=∫ w, w^p ∂(s.law : Measure ℝ) :=
    integral_congr_ae (s.nonneg.mono (fun w hw => by
      change |w|^p=w^p
      rw [abs_of_nonneg hw]))
  rw [hBare,←funext hOut,hAbs 3] at h₃
  have h₁ : (∫ w, |w| ∂(s.law : Measure ℝ)) = ∫ w, w ∂(s.law : Measure ℝ) := by
    simpa only [pow_one] using hAbs 1
  rw [h₁] at h₃
  refine ⟨⟨s.law,s.nonneg,s.ward,hOut⟩,h₂,?_⟩
  change 2*(∫ w, w^3 ∂(s.law : Measure ℝ)) =
    4*Γ^2*(2*∫ w,w ∂(s.law : Measure ℝ))+16*Γ^2*(∫ t, (K.val t)^2)
  simp only [pow_two] at h₃ ⊢
  linear_combination 2 * h₃

end SKCold
end

#print axioms SKCold.physicalFixedPoint_second_third_ward_of_marked_fock
