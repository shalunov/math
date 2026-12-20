module
public import SKColdOriginalHighFieldCap
public import SKColdPicardPositiveTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical Topology
namespace SKCold

/-- At every physical Γ≥2, the true cap is now a theorem rather than a
hypothesis of the Picard cone. The only unassembled microscopic input is
the exact finite-mode normalized Gibbs match at strictly positive
interior mark times. Spectral existence, continuity, inverse moment,
atomlessness, strict thermal cap, and cold convergence are derived. -/
theorem physicalHighField_canonical_from_positive_marked_trace
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 2≤Γ)
    (h : ∀ (σ : ProbabilityMeasure ℝ) (n : ℕ),
      ((∀ᵐ w ∂(σ : Measure ℝ),0<w) ∧ Integrable (fun w=>2/w) (σ : Measure ℝ) ∧
        (∫ w,2/w ∂(σ : Measure ℝ))<Γ) →
      ∀ β>0, ∀ t>0, t<β/2 →
        physicalCyclicResponse μ β (SKFock.bareTime (σ : Measure ℝ) n) t=
          (canonicalPicardExactFrame (σ : Measure ℝ) Γ n).gibbsSpinLag β t) :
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
  intro hΓ₁
  let hg := zero_lt_one.trans hΓ₁
  obtain ⟨hI,hM⟩ := physicalLineLeast_high_field_cap prior hΓ
  have hOne : (Γ-1)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0<Γ-1)).mpr (by linarith)
  have hCap := hM.trans hOne
  have hGate := canonicalPicardMarkedGibbsGate_of_positive_exact_trace prior hg h
  obtain ⟨_,s,h0,hSp,hInt,hInv,hEq,_⟩ :=
    physicalCanonicalPicard_cone_cap_of_marked_fock prior hΓ₁ (physicalLineLeast μ)
      (physicalLineLeast_nonneg prior hg) hI hCap (fun t=>(physicalLineLeast_fixed prior hg t).le) hGate
  obtain ⟨hTherm,hCold,hL1⟩ := original_one_site_cold_of_spectral_picard prior hΓ₁ hSp hInt hCap
  exact ⟨s,h0,hSp,hInt,hInv,hEq,hM,hTherm,hCold,hL1⟩

end SKCold
end
#print axioms SKCold.physicalHighField_canonical_from_positive_marked_trace
