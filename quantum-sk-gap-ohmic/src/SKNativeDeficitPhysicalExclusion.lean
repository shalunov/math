module

public import SKNativeDeficitExactExclusion
public import SKNativeR102ThresholdCertificate
public import SKNativeColdCompactSpectra
public import SKNativePhysicalDeficitOriginal

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked SKCold.R102Threshold
open scoped ENNReal Classical
namespace SKCold

theorem r102_sharp_lower_certificate : Deficit.SourceDeficitCertificate :=
  ⟨fun _ hM=>r102_deficits_outer_range hM.le,r102_threshold_cells⟩

/-- The precise residual finite-to-continuum fifth Ward gate for the
actual least Picard lag at the test field. The exact same normalized
law is used for the already checked second and third identities. -/
def R102ActualCanonicalFifthGate (m : Measure PathP) [IsProbabilityMeasure m] : Prop :=
  ∀ s : PhysicalPicardSpectrum g (physicalLineLeast m).val,
    Integrable (physicalLineLeast m).val → lineMass (physicalLineLeast m)≤1 →
    Integrable (fun w : ℝ=>|w|^5) (s.law : Measure ℝ) ∧
    2*Deficit.moment (s.law : Measure ℝ) 5≤
      (16*G^2+16*G)*(2*Deficit.moment (s.law : Measure ℝ) 1)+
      (128*G^2+192*G)*(∫ t,((physicalLineLeast m).val t)^2)+
      64*G*(∫ t,(physicalLineLeast m).val t*
        (∫ u,(physicalLineLeast m).val u*(physicalLineLeast m).val (-t-u)))

/-- The actual positive spectral law is unique, so the fifth Ward may
be proved for any genuine physical probability representing this lag. -/
theorem canonical_r102_spectral_law_same
    {C : ℝ→ℝ} (s t : PhysicalPicardSpectrum g C) : s.law=t.law := by
  apply SK.cold_laplace_unique s.nonneg t.nonneg
  intro k
  have he (u : PhysicalPicardSpectrum g C) : SK.coldLaplaceLag u.law (k:ℝ)=C k := by
    rw [u.lag]
    unfold SK.coldLaplaceLag Passive.line
    apply integral_congr_ae
    refine Eventually.of_forall fun w=>?_
    rw [abs_of_nonneg (Nat.cast_nonneg k)]
    rw [Real.exp_eq_exp]
    ring
  exact (he s).trans (he t).symm

theorem canonical_r102_fifth_gate_of_one_law
    {m : Measure PathP} [IsProbabilityMeasure m]
    (h : Integrable (physicalLineLeast m).val → lineMass (physicalLineLeast m)≤1 →
      ∃ s : PhysicalPicardSpectrum g (physicalLineLeast m).val,
        Integrable (fun w : ℝ=>|w|^5) (s.law : Measure ℝ) ∧
        2*Deficit.moment (s.law : Measure ℝ) 5≤
          (16*G^2+16*G)*(2*Deficit.moment (s.law : Measure ℝ) 1)+
          (128*G^2+192*G)*(∫ t,((physicalLineLeast m).val t)^2)+
          64*G*(∫ t,(physicalLineLeast m).val t*
            (∫ u,(physicalLineLeast m).val u*(physicalLineLeast m).val (-t-u)))) :
    R102ActualCanonicalFifthGate m := by
  intro s hi hm
  obtain ⟨t,ht⟩ := h hi hm
  rwa [canonical_r102_spectral_law_same s t]

theorem original_canonical_no_cap_at_r102_test_of_fifth
    {m : Measure PathP} [IsProbabilityMeasure m] (prior : RateP g m)
    (hFK : CanonicalPicardMarkedGibbsGate m g) (hFifth : R102ActualCanonicalFifthGate m) :
    ¬ CappedPhysicalLine m := by
  intro hCap
  let K := physicalLineLeast m
  have hg : 1<g := by norm_num [g]
  have hg₀ : 0<g := zero_lt_one.trans hg
  have hStrict : (∫ t,K.val t)<g := hCap.2.trans_lt hg
  have hFix := physicalLineLeast_fixed prior hg₀
  obtain ⟨_,u,_,_,_,_,_,_⟩ :=
    physicalCanonicalPicard_cone_cap_of_marked_fock prior hg K
      (physicalLineLeast_nonneg prior hg₀) hCap.1 hCap.2 (fun t=>(hFix t).le) hFK
  obtain ⟨s,h₂,h₃⟩ := physicalFixedPoint_second_third_ward_of_marked_fock prior hg₀ K u hCap.1 hStrict hFix hFK
  let μ : Measure ℝ := s.law
  have hp : ∀ᵐ w ∂μ,0<w := s.positive_of_integrable hCap.1
  have hC : Passive.line μ=K.val := (funext s.lag).symm
  have hI : Integrable (Passive.line μ) := hC.symm ▸ hCap.1
  have hc : Continuous (Passive.line μ) := Passive.continuous_line ⟨hp, by
    intro hm
    have hh : μ univ=1 := measure_univ
    rw [hm] at hh
    simp at hh⟩
  have hb (t : ℝ) : ‖Passive.line μ t‖≤1 := by
    rw [hC,Real.norm_eq_abs]
    exact K.property.2 t
  obtain ⟨hχ,hχEq⟩ := s.susceptibility hCap.1
  have hχCap : (∫ w,2/w ∂μ)≤1 := by rw [←hχEq]; exact hCap.2
  obtain ⟨h5,h₅⟩ := hFifth s hCap.1 hCap.2
  obtain ⟨σ,hσ,hσp,hSchur⟩ := physical_fixedPoint_proper_stieltjes_of_marked_fock prior hg₀ K s hCap.1 hStrict hFix hFK
  let _ : IsFiniteMeasure σ := hσ
  have hInt₂ : Integrable (fun w : ℝ=>w^2) μ := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w=>sq_nonneg w)).mpr
      (h₂.trans_lt ENNReal.ofReal_lt_top)
  have hReal₂ : (∫ w,w^2 ∂μ)=4*G := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun w=>sq_nonneg w)
      (by unfold G; positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hInt₂ (Eventually.of_forall fun w=>sq_nonneg w)]
    exact h₂
  have hAbs (j : ℕ) : Deficit.moment μ j=∫ w,w^j ∂μ := by
    exact integral_congr_ae (hp.mono fun w hw=>by change |w|^j=w^j; rw [abs_of_pos hw])
  have hCanon₃ : 2*Deficit.moment μ 3=4*G*(2*Deficit.moment μ 1)+16*G*(∫ t,(Passive.line μ t)^2) := by
    rw [hAbs,hAbs,hC]
    simpa only [pow_one,G] using h₃
  have hCanon₅ : 2*Deficit.moment μ 5≤(16*G^2+16*G)*(2*Deficit.moment μ 1)+
      (128*G^2+192*G)*(∫ t,(Passive.line μ t)^2)+
      64*G*(∫ t,Passive.line μ t*(∫ u,Passive.line μ u*Passive.line μ (-t-u))) := by
    rw [hC]
    exact h₅
  exact Deficit.exact_source_spectral_exclusion r102_sharp_lower_certificate μ σ hp hσp
    hχ hχCap hI hc hb h5 hReal₂ hCanon₃ hCanon₅ (by
      intro z hz
      simpa only [SKFock.selfBathAxis,SKFock.bareKernel,Deficit.axis] using hSchur z hz)

theorem original_canonical_sharp_threshold_of_fifth
    (m : ℝ→Measure PathP) [∀ q,IsProbabilityMeasure (m q)] (prior : RateFamily m)
    (hFK : CanonicalPicardMarkedGibbsGate (m g) g)
    (hFifth : R102ActualCanonicalFifthGate (m g)) :
    let q := PhysicalCapThreshold m
    PhysicalCapRates m=Ici q ∧ g<q ∧ q<(19/10:ℝ) ∧
    lineMass (physicalLineLeast (m q))=1 ∧
    ∀ r>q,lineMass (physicalLineLeast (m r))<1 := by
  have hNo := original_canonical_no_cap_at_r102_test_of_fifth
    (prior g (by norm_num [g])) hFK hFifth
  obtain ⟨hh,hg,_,_,hSat,hAbove⟩ :=
    original_canonical_threshold_sharp_from_lower_exclusion m prior (fun h=>hNo h.2)
  exact ⟨hh,hg,original_canonical_threshold_strict_upper_test m prior,hSat,hAbove⟩

/-- The original marked Gibbs trace is now discharged by the actual
finite-cutoff exact spin trace; only the fifth Ward remains as input. -/
theorem original_canonical_sharp_threshold_from_actual_fifth
    (m : ℝ→Measure PathP) [∀ q,IsProbabilityMeasure (m q)] (prior : RateFamily m)
    (hFifth : R102ActualCanonicalFifthGate (m g)) :
    let q := PhysicalCapThreshold m
    PhysicalCapRates m=Ici q ∧ g<q ∧ q<(19/10:ℝ) ∧
    lineMass (physicalLineLeast (m q))=1 ∧
    ∀ r>q,lineMass (physicalLineLeast (m r))<1 := by
  have hg : 0<g := by norm_num [g]
  exact original_canonical_sharp_threshold_of_fifth m prior
    (canonicalPicardMarkedGibbsGate_original (prior g hg) hg) hFifth

end SKCold
#print axioms SKCold.r102_sharp_lower_certificate
#print axioms SKCold.original_canonical_no_cap_at_r102_test_of_fifth
#print axioms SKCold.original_canonical_sharp_threshold_of_fifth
#print axioms SKCold.original_canonical_sharp_threshold_from_actual_fifth
