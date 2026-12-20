module

public import SKColdOriginalPicardGate
public import SKColdHighFieldPicard

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal Topology
namespace SKCold

/-- Actual finite original cutoff cold identification for every exact
ground frame. The thermal circle is the same physical RateP loop all
the way through. Multiplicity is preserved in the true ground mixture. -/
theorem original_cutoff_cold_line_eq_ground_mixture
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (σ : ProbabilityMeasure ℝ)
    (hpos : ∀ᵐ w ∂(σ : Measure ℝ),0<w)
    (hχ : Integrable (fun w=>2/w) (σ : Measure ℝ))
    (hStrict : (∫ w,2/w ∂(σ : Measure ℝ))<Γ)
    (n : ℕ) (b : SKFock.CutoffGround (σ : Measure ℝ) Γ n) (t : ℝ) :
    let J := SKFock.canonicalCutoffColdBath (σ : Measure ℝ) hpos probReal_univ n
    (physicalFreeLineUpdate μ J).val t=b.gibbsMixLag t := by
  intro J
  by_cases hz : t=0
  · subst t
    let _ : IsProbabilityMeasure b.gibbsMixLaw := b.gibbsMixLaw_probability
    rw [physicalFreeLineUpdate_at_zero]
    simp only [SKFock.CutoffGround.gibbsMixLag,Passive.line,abs_zero,mul_zero,
      Real.exp_zero,integral_const,probReal_univ,smul_eq_mul,mul_one]
  · obtain ⟨hC,hI,he,hn,hm,hS⟩ :=
      SKFock.canonicalCutoffColdBath_exact (σ : Measure ℝ) hpos probReal_univ hχ Γ hStrict n
    have hL := physicalFixedBath_circle_to_line prior hΓ J hC hI he hn hm hS t
    apply tendsto_nhds_unique hL
    refine (b.gibbsSpinLag_tendsto t).congr' ?_
    filter_upwards [eventually_gt_atTop (2*|t|)] with β hβ
    have hβ₀ : 0<β := by linarith [abs_nonneg t]
    have ht₂ : |t|<β/2 := by linarith
    by_cases ht : 0<t
    · rw [abs_of_pos ht] at ht₂
      exact (original_cutoff_positive_gibbs_spin_lag prior hΓ (σ : Measure ℝ) n b hβ₀ ht ht₂).symm
    · have ht' : t<0 := lt_of_le_of_ne (le_of_not_gt ht) hz
      have hR := physicalCyclicResponse_interior_even prior hΓ hβ₀ hC hI he hn hm ht₂
      have hP := original_cutoff_positive_gibbs_spin_lag prior hΓ (σ : Measure ℝ) n b hβ₀
        (neg_pos.mpr ht') (by simpa only [abs_of_neg ht'] using ht₂)
      have hE : b.gibbsSpinLag β (-t)=b.gibbsSpinLag β t := by
        unfold SKFock.CutoffGround.gibbsSpinLag
        rw [abs_neg]
      exact (hR.trans (hP.trans hE)).symm

/-- At every original physical Γ≥2, every nonzero canonical Picard
stage has an actual normalized positive spectral law. The independent
original finite marked trace has been discharged, and the cap is
the checked original physical high-field bound. -/
theorem physicalHighField_original_picard_stages
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 2≤Γ) :
    ∀ j, Nonempty (PhysicalPicardSpectrum Γ (physicalFreeLineIter μ (j+1)).val) := by
  have hΓ₁ : 1<Γ := lt_of_lt_of_le (by norm_num) hΓ
  have hg := zero_lt_one.trans hΓ₁
  obtain ⟨hI,hM⟩ := physicalLineLeast_high_field_cap prior hΓ
  have hOne : (Γ-1)⁻¹≤1 := (inv_le_one₀ (by linarith : 0<Γ-1)).mpr (by linarith)
  exact (physicalCanonicalPicard_cone_cap_of_marked_fock prior hΓ₁ (physicalLineLeast μ)
    (physicalLineLeast_nonneg prior hg) hI (hM.trans hOne)
    (fun t=>(physicalLineLeast_fixed prior hg t).le)
    (canonicalPicardMarkedGibbsGate_original prior hg)).1

/-- Unconditional original one-site physical canonical and cold result
at Γ≥2. The actual zero-started free-line least solution is spectral,
normalized, atomless at zero and integrable, with the stated mass cap.
Every true circle has strict thermal mass <1 and both literal pointwise
and whole-line L¹ cold limits. No t=β/2 match, finite basis fit,
or extra spectral premise is assumed. This does not assert original
many-spin thermodynamic selection. -/
theorem physicalHighField_original_canonical_and_cold
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 2≤Γ) :
    let hΓ₁ : 1<Γ := lt_of_lt_of_le (by norm_num) hΓ
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val,
      (s.law : Measure ℝ) {0}=0 ∧
      Transfer.Spectral (physicalLineLeast μ).val ∧
      Integrable (physicalLineLeast μ).val ∧
      Integrable (fun w=>2/w) (s.law : Measure ℝ) ∧
      lineMass (physicalLineLeast μ)=(∫ w,2/w ∂(s.law : Measure ℝ)) ∧
      lineMass (physicalLineLeast μ)≤(Γ-1)⁻¹ ∧
      (∀ β>0, (∫ x,physicalCenteredCold prior (zero_lt_one.trans hΓ₁) β x)<1) ∧
      (∀ t,Tendsto (fun β : ℝ => physicalCenteredCold prior (zero_lt_one.trans hΓ₁) β t)
        atTop (𝓝 ((physicalLineLeast μ).val t))) ∧
      Tendsto (fun β : ℝ => ∫ x,|physicalCenteredCold prior (zero_lt_one.trans hΓ₁) β x-
        (physicalLineLeast μ).val x|) atTop (𝓝 0) := by
  have hg : 0<Γ := lt_of_lt_of_le (by norm_num) hΓ
  apply physicalHighField_canonical_from_positive_marked_trace prior hΓ
  intro σ n _ β hβ t ht hT
  exact original_cutoff_positive_gibbs_spin_lag prior hg (σ : Measure ℝ) n
    (canonicalPicardExactFrame (σ : Measure ℝ) Γ n) hβ ht hT

/-- Removing the literal finite cutoff after taking the actual finite
Gibbs ground-spin mixture gives the same literal free-line update.
The convergence is pointwise on every physical lag, from the existing
bounded-bath convergence and exact per-cutoff physical identification. -/
theorem original_cutoff_mixtures_tendsto_physical_line_update
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (input : PhysicalPicardSpectrum Γ K.val) (hI : Integrable K.val)
    (hStrict : (∫ x,K.val x)<Γ)
    (b : ∀ n,SKFock.CutoffGround (input.law : Measure ℝ) Γ n) (t : ℝ) :
    Tendsto (fun n : ℕ => (b n).gibbsMixLag t) atTop
      (𝓝 ((physicalFreeLineUpdate μ K).val t)) := by
  let σ : ProbabilityMeasure ℝ := input.law
  have hp : ∀ᵐ w ∂(σ : Measure ℝ),0<w := input.positive_of_integrable hI
  have hMass : (σ : Measure ℝ).real univ=1 := probReal_univ
  obtain ⟨hχ,hId⟩ := input.susceptibility hI
  have hs : (∫ w,2/w ∂(σ : Measure ℝ))<Γ := by rw [←hId]; exact hStrict
  let J (n : ℕ) := SKFock.canonicalCutoffColdBath (σ : Measure ℝ) hp hMass n
  have hL (n : ℕ) (t : ℝ) : (J n).val t≤K.val t :=
    (SKFock.bareTime_le_line (σ : Measure ℝ) n t hp).trans_eq (input.lag t).symm
  have hN (n : ℕ) (t : ℝ) : 0≤(J n).val t :=
    SKFock.bareTime_nonneg (σ : Measure ℝ) n t
  obtain ⟨e,he,hU⟩ := SKFock.bareTime_global_uniform_bound (σ : Measure ℝ) hp hχ
  have hLim (t : ℝ) : Tendsto (fun n=>(J n).val t) atTop (𝓝 (K.val t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm,input.lag t]
    exact (hU n t).trans_lt hn
  refine (physicalFreeLineUpdate_tendsto_of_lower_bath prior hΓ K J hN hL hLim t).congr' ?_
  exact Eventually.of_forall fun n =>
    original_cutoff_cold_line_eq_ground_mixture prior hΓ σ hp hχ hs n (b n) t

/-- In the actual high-field canonical solution, the original finite
cutoff ground-mixture spin lags converge to the same least physical
line. This is the n-cutoff limit after the separate true cold limit,
not an interchange of β and cutoff or the SK volume. -/
theorem physicalHighField_original_cutoff_ground_convergence
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 2≤Γ) :
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val,
      ∀ t,Tendsto (fun n : ℕ =>
        (canonicalPicardExactFrame (s.law : Measure ℝ) Γ n).gibbsMixLag t)
          atTop (𝓝 ((physicalLineLeast μ).val t)) := by
  have hg : 0<Γ := lt_of_lt_of_le (by norm_num) hΓ
  obtain ⟨s,_,_,hI,_,_,hMass,_,_,_⟩ := physicalHighField_original_canonical_and_cold prior hΓ
  refine ⟨s,fun t=>?_⟩
  have hOne : (Γ-1)⁻¹≤1 := (inv_le_one₀ (by linarith : 0<Γ-1)).mpr (by linarith)
  have hStrict : (∫ x,(physicalLineLeast μ).val x)<Γ :=
    (hMass.trans hOne).trans_lt (lt_of_lt_of_le (by norm_num) hΓ)
  have h := original_cutoff_mixtures_tendsto_physical_line_update prior hg
    (physicalLineLeast μ) s hI hStrict
    (canonicalPicardExactFrame (s.law : Measure ℝ) Γ) t
  rw [physicalLineLeast_fixed prior hg t] at h
  exact h

end SKCold
#print axioms SKCold.original_cutoff_cold_line_eq_ground_mixture
#print axioms SKCold.physicalHighField_original_picard_stages
#print axioms SKCold.physicalHighField_original_canonical_and_cold
#print axioms SKCold.original_cutoff_mixtures_tendsto_physical_line_update
#print axioms SKCold.physicalHighField_original_cutoff_ground_convergence
