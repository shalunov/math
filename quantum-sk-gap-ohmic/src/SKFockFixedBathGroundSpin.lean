module

public import SKFockGibbsSpinSecondMoment
public import SKFockGibbsMixtureCutoffClient
public import SKFockCutoffColdBath
public import SKColdFixedBathStrongLimit

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set Marked
open scoped ENNReal Topology

variable {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}

theorem CutoffGround.gibbsMixLaw_probability (b : CutoffGround μ Γ n) :
    IsProbabilityMeasure b.gibbsMixLaw :=
  original_fock_groundMixture_spin_probability _ (cutoffGrid_pos n) Γ
    (oscillatorCoupling μ n) b.basis b.energy b.vec b.vec_exact b.eigen b.i₀

theorem CutoffGround.gibbsMixLaw_ward_exact (b : CutoffGround μ Γ n) :
    (∫⁻ w, ENNReal.ofReal (w^2) ∂b.gibbsMixLaw) = ENNReal.ofReal (4*Γ^2) :=
  original_fock_groundMixture_spin_second_moment _ (cutoffGrid_pos n) Γ
    (oscillatorCoupling μ n) b.basis b.energy b.vec b.vec_exact b.eigen b.i₀

/-- Exact finite-mode cold output when the true centered finite-circle
two-pin law is identified with the actual finite oscillator Gibbs trace.
There is no hypothesized cold spectral identity or choice of a pure ground
state. The `TraceMatch` input is solely finite positive temperature. -/
theorem actual_fixed_cutoff_cold_spin_law (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hmass : μ.real univ=1)
    (hχ : Integrable (fun w => 2/w) μ) {Γ : ℝ} (hΓ : 0<Γ)
    (hstrict : (∫ w,2/w ∂μ)<Γ) (n : ℕ) (b : CutoffGround μ Γ n)
    {m : Measure PathP} [IsProbabilityMeasure m] (prior : RateP Γ m)
    (traceMatch : ∀ β>0, ∀ t, |t|≤β/2 →
      SKCold.physicalCyclicResponse m β (bareTime μ n) t = b.gibbsSpinLag β t) :
    let K := canonicalCutoffColdBath μ hpos hmass n
    (∀ t, (SKCold.physicalFreeLineUpdate m K).val t=b.gibbsMixLag t) ∧
      b.gibbsMixLaw {0}=0 ∧
      IsProbabilityMeasure b.gibbsMixLaw ∧
      (∀ᵐ w ∂b.gibbsMixLaw, 0≤w) ∧
      (∫⁻ w, ENNReal.ofReal (w^2) ∂b.gibbsMixLaw)=ENNReal.ofReal (4*Γ^2) := by
  intro K
  obtain ⟨hC,hI,he,hp,hm,hs⟩ := canonicalCutoffColdBath_exact μ hpos hmass hχ Γ hstrict n
  have hlag (t : ℝ) : (SKCold.physicalFreeLineUpdate m K).val t=b.gibbsMixLag t := by
    have hT := SKCold.physicalFixedBath_circle_to_line prior hΓ K hC hI he hp hm hs t
    have hG := b.gibbsSpinLag_tendsto t
    apply tendsto_nhds_unique hT
    refine hG.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*|t|)] with β hβ hcont
    exact (traceMatch β hβ t (by linarith)).symm
  have hInt : Integrable b.gibbsMixLag := by
    have hI' := SKCold.physicalFixedBath_free_line_integrable prior hΓ K.val hC hI he hp hm hs
    refine hI'.congr (Eventually.of_forall fun t => ?_)
    exact (SKCold.uncappedFreeLineValue_eq K t).trans (hlag t)
  have := b.gibbsMixLaw_finite
  exact ⟨hlag, no_elastic_of_integrable_positive_full_lag b.gibbsMixLaw
    b.gibbsMixLaw_nonnegative_support hInt, b.gibbsMixLaw_probability,
    b.gibbsMixLaw_nonnegative_support,b.gibbsMixLaw_ward_exact⟩

end SKFock

#print axioms SKFock.CutoffGround.gibbsMixLaw_probability
#print axioms SKFock.CutoffGround.gibbsMixLaw_ward_exact
#print axioms SKFock.actual_fixed_cutoff_cold_spin_law
