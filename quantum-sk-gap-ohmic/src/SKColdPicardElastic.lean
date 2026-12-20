module
public import SKColdPhysicalPicardSpectrum
public import SKFockGibbsGroundElastic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal
namespace SKCold

/-- Apply the checked ground atomlessness criterion to the exact
normalized canonical Picard law, once its actual lag is integrable. -/
theorem PhysicalPicardSpectrum.no_elastic {Γ : ℝ} {C : ℝ→ℝ} (s : PhysicalPicardSpectrum Γ C)
    (hI : Integrable C) : (s.law : Measure ℝ) {0}=0 := by
  have heq := funext s.lag
  exact SKFock.no_elastic_of_integrable_positive_full_lag (s.law : Measure ℝ)
    s.nonneg (heq ▸ hI)

theorem PhysicalPicardSpectrum.positive_of_integrable {Γ : ℝ} {C : ℝ→ℝ}
    (s : PhysicalPicardSpectrum Γ C) (hI : Integrable C) :
    ∀ᵐ w ∂(s.law : Measure ℝ),0<w := by
  have hZ : ∀ᵐ w ∂(s.law : Measure ℝ), w≠0 := by
    apply ae_iff.mpr
    have h : ({w : ℝ | ¬ w≠0}:Set ℝ) = {0} := by ext w; simp
    rw [h]
    exact s.no_elastic hI
  filter_upwards [s.nonneg,hZ] with w h0 hw
  exact lt_of_le_of_ne h0 (Ne.symm hw)

theorem PhysicalPicardSpectrum.toSpectral {Γ : ℝ} {C : ℝ→ℝ}
    (s : PhysicalPicardSpectrum Γ C) (hI : Integrable C) : Transfer.Spectral C :=
  ⟨(s.law : Measure ℝ),inferInstance,s.positive_of_integrable hI,funext s.lag⟩

theorem PhysicalPicardSpectrum.susceptibility {Γ : ℝ} {C : ℝ→ℝ}
    (s : PhysicalPicardSpectrum Γ C) (hI : Integrable C) :
    Integrable (fun w=>2/w) (s.law : Measure ℝ) ∧
      (∫ t,C t)=∫ w,2/w ∂(s.law : Measure ℝ) := by
  have hEq := funext s.lag
  have h' : Integrable (Passive.line (s.law : Measure ℝ)) := hEq ▸ hI
  have h := Transfer.spectral_integral (s.positive_of_integrable hI) h'
  exact ⟨h.1,(congrArg (fun f : ℝ→ℝ => ∫ t,f t) hEq).trans h.2.1⟩

end SKCold
end
#print axioms SKCold.PhysicalPicardSpectrum.no_elastic
#print axioms SKCold.PhysicalPicardSpectrum.positive_of_integrable
#print axioms SKCold.PhysicalPicardSpectrum.susceptibility
#print axioms SKCold.PhysicalPicardSpectrum.toSpectral
