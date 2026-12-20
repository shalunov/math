module
public import SKColdPicardWeakLimit
public import SKColdPicardCap
public import SKColdPicardElastic
public import SKColdCanonicalIterateDirect
public import SKFockFixedBathGroundSpin
public import SKFockCanonicalWeakMatch
public import SKFockBareUniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal
namespace SKCold

/-- The pending original physical input, isolated at exactly the finite
oscillator stage. There is no spectral output assumption about the
continuum retarded line. The law in the equality is the literal normalized
Gibbs spin trace of the specific original finite Fock Hamiltonian, evaluated
on the strict nonzero physical centered arc, not an arbitrary fitted
Laplace law. The time seam is irrelevant to the real β→∞ comparison. -/
def CanonicalPicardMarkedGibbsGate (μ : Measure PathP) (Γ : ℝ) : Prop :=
  ∀ (σ : ProbabilityMeasure ℝ) (n : ℕ),
    ((∀ᵐ w ∂(σ : Measure ℝ), 0<w) ∧ Integrable (fun w=>2/w) (σ : Measure ℝ) ∧
      (∫ w,2/w ∂(σ : Measure ℝ))<Γ) →
    ∃ b : SKFock.CutoffGround (σ : Measure ℝ) Γ n,
      ∀ β>0,∀ t,0 < abs t → abs t < β/2 →
        physicalCyclicResponse μ β (SKFock.bareTime (σ : Measure ℝ) n) t=b.gibbsSpinLag β t

/-- Basis existence is already the checked compact-resolvent conclusion.
The pending input is only the finite marked trace identification. -/
noncomputable def canonicalPicardExactFrame (σ : Measure ℝ) (Γ : ℝ) (n : ℕ) :
    SKFock.CutoffGround σ Γ n :=
  Classical.choice (SKFock.exact_cutoff_ground_nonempty σ Γ n)

theorem canonicalPicardMarkedGibbsGate_of_exact_trace {μ : Measure PathP} {Γ : ℝ}
    (h : ∀ (σ : ProbabilityMeasure ℝ) (n : ℕ),
      ((∀ᵐ w ∂(σ : Measure ℝ),0<w) ∧ Integrable (fun w=>2/w) (σ : Measure ℝ) ∧
        (∫ w,2/w ∂(σ : Measure ℝ))<Γ) →
      ∀ β>0,∀ t, 0 < abs t → abs t < β/2 →
        physicalCyclicResponse μ β (SKFock.bareTime (σ : Measure ℝ) n) t=
          (canonicalPicardExactFrame (σ : Measure ℝ) Γ n).gibbsSpinLag β t) :
    CanonicalPicardMarkedGibbsGate μ Γ :=
  fun σ n hσ => ⟨canonicalPicardExactFrame (σ : Measure ℝ) Γ n, h σ n hσ⟩

/-- After the exact finite marked Gibbs inputs, the literal continuum
Picard update is spectral without being assumed spectral. The original
fixed-input comparison realizes each finite law, the actual bare
approximants order/converge to the same kernel, and the 4Γ² cap yields
an actual normalized real spectral weak limit. -/
theorem physicalPicard_spectral_step_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (input : PhysicalPicardSpectrum Γ K.val) (hI : Integrable K.val)
    (hStrict : (∫ x,K.val x)<Γ) (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    Nonempty (PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ K).val) := by
  let σ : ProbabilityMeasure ℝ := input.law
  have hp : ∀ᵐ w ∂(σ : Measure ℝ),0<w := input.positive_of_integrable hI
  have hMass : (σ : Measure ℝ).real univ=1 := probReal_univ
  obtain ⟨hχ,hId⟩ := input.susceptibility hI
  have hs : (∫ w,2/w ∂(σ : Measure ℝ))<Γ := by
    rw [←hId]
    exact hStrict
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
  have hPhysical (n : ℕ) :
      Nonempty (PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ (J n)).val) := by
    obtain ⟨b,htrace⟩ := hFK σ n ⟨hp,hχ,hs⟩
    have hProb := b.gibbsMixLaw_probability
    let ν : ProbabilityMeasure ℝ := ⟨b.gibbsMixLaw,hProb⟩
    have hEq (t : ℝ) : (physicalFreeLineUpdate μ (J n)).val t=b.gibbsMixLag t := by
      by_cases h0 : t=0
      · subst t
        let _ : IsProbabilityMeasure b.gibbsMixLaw := hProb
        rw [physicalFreeLineUpdate_at_zero]
        simp only [SKFock.CutoffGround.gibbsMixLag,Passive.line,abs_zero,mul_zero,
          Real.exp_zero,integral_const,probReal_univ,smul_eq_mul,mul_one]
      · obtain ⟨hc,hi,he,hp',hm,hS⟩ :=
          SKFock.canonicalCutoffColdBath_exact (σ : Measure ℝ) hp hMass hχ Γ hs n
        have hA := physicalFixedBath_circle_to_line prior hΓ (J n) hc hi he hp' hm hS t
        apply tendsto_nhds_unique hA
        refine (b.gibbsSpinLag_tendsto t).congr' ?_
        filter_upwards [eventually_gt_atTop (2*|t|)] with β hβ
        have hpos : 0 < abs t := abs_pos.mpr h0
        exact (htrace β (by linarith) t hpos (by linarith)).symm
    exact ⟨⟨ν,b.gibbsMixLaw_nonnegative_support,b.gibbsMixLaw_ward_exact.le,hEq⟩⟩
  let chooser (n : ℕ) := Classical.choice (hPhysical n)
  obtain ⟨s,φ,hφ,hWeak⟩ := physicalPicardSpectrum_of_pointwise_limit chooser
    (physicalFreeLineUpdate_tendsto_of_lower_bath prior hΓ K J hN hL hLim)
  exact ⟨s⟩

/-- Canonical Picard spectral cone at a field admitting a literal bounded
capped supersolution. All stages use the same actual free-line update;
mass and atomlessness are proved rather than assumed of its output.
The only remaining physical hypothesis for this cone is the finite
marked Gibbs input stated exactly in CanonicalPicardMarkedGibbsGate. -/
theorem physicalCanonicalPicard_cone_cap_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ) (B : ColdIterBath)
    (hBn : ∀ t,0≤B.val t) (hBI : Integrable B.val)
    (hBcap : (∫ t,B.val t)≤1)
    (hSuper : ∀ t,(physicalFreeLineUpdate μ B).val t≤B.val t)
    (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    (∀ j, Nonempty (PhysicalPicardSpectrum Γ (physicalFreeLineIter μ (j+1)).val)) ∧
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val,
      (s.law : Measure ℝ) {0}=0 ∧
      Transfer.Spectral (physicalLineLeast μ).val ∧
      Integrable (physicalLineLeast μ).val ∧
      Integrable (fun w=>2/w) (s.law : Measure ℝ) ∧
      (∫ t,(physicalLineLeast μ).val t)=(∫ w,2/w ∂(s.law : Measure ℝ)) ∧
      (∫ t,(physicalLineLeast μ).val t)≤1 := by
  have hg : 0<Γ := zero_lt_one.trans hΓ
  obtain ⟨hi,hFinalI,hFinalM⟩ := physicalPicard_cap_of_original_super prior hg B hBn hBI hBcap hSuper
  have hJ (j : ℕ) : Nonempty (PhysicalPicardSpectrum Γ (physicalFreeLineIter μ (j+1)).val) := by
    induction j with
    | zero => exact ⟨physicalFreeLineIter_one_spectrum prior hg⟩
    | succ j ih =>
      let K := physicalFreeLineIter μ (j+1)
      have hStep := hi (j+1)
      exact physicalPicard_spectral_step_of_marked_fock prior hg K (Classical.choice ih)
        hStep.1 (hStep.2.trans_lt hΓ) hFK
  refine ⟨hJ,?_⟩
  let u (n : ℕ) := Classical.choice (hJ n)
  have hShift : Tendsto (fun j : ℕ=>j+1) atTop atTop :=
    tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun j hj => by omega))
  have hLimit (t : ℝ) :
      Tendsto (fun j=>(physicalFreeLineIter μ (j+1)).val t) atTop (𝓝 ((physicalLineLeast μ).val t)) :=
    (depthSupBath_tendsto (physicalFreeLineIter μ) t (physicalFreeLineIter_mono prior hg t)).comp hShift
  obtain ⟨s,φ,hφ,hWeak⟩ := physicalPicardSpectrum_of_pointwise_limit u hLimit
  obtain ⟨hInv,hEq⟩ := s.susceptibility hFinalI
  exact ⟨s,s.no_elastic hFinalI,s.toSpectral hFinalI,hFinalI,hInv,hEq,hFinalM⟩

/-- Same literal canonical solution for each positive-temperature circle,
with the printed strict thermal cap and both actual cold convergences.
The only unassembled model input is the named finite marked Gibbs gate;
no additional physical/spectral fit is imposed at zero temperature. -/
theorem physicalCanonicalPicard_actual_cold_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ) (B : ColdIterBath)
    (hBn : ∀ t,0≤B.val t) (hBI : Integrable B.val)
    (hBcap : (∫ t,B.val t)≤1)
    (hSuper : ∀ t,(physicalFreeLineUpdate μ B).val t≤B.val t)
    (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    (∀ β>0, (∫ x,physicalCenteredCold prior (zero_lt_one.trans hΓ) β x)<1) ∧
    (∀ t,Tendsto (fun β : ℝ => physicalCenteredCold prior (zero_lt_one.trans hΓ) β t)
      atTop (𝓝 ((physicalLineLeast μ).val t))) ∧
    Tendsto (fun β : ℝ => ∫ x,|physicalCenteredCold prior (zero_lt_one.trans hΓ) β x-
      (physicalLineLeast μ).val x|) atTop (𝓝 0) := by
  obtain ⟨_,s,_,hSpec,hI,_,_,hM⟩ :=
    physicalCanonicalPicard_cone_cap_of_marked_fock prior hΓ B hBn hBI hBcap hSuper hFK
  exact original_one_site_cold_of_spectral_picard prior hΓ hSpec hI hM

end SKCold
end
#print axioms SKCold.physicalPicard_spectral_step_of_marked_fock
#print axioms SKCold.physicalCanonicalPicard_cone_cap_of_marked_fock
#print axioms SKCold.physicalCanonicalPicard_actual_cold_of_marked_fock
#print axioms SKCold.canonicalPicardExactFrame
#print axioms SKCold.canonicalPicardMarkedGibbsGate_of_exact_trace
