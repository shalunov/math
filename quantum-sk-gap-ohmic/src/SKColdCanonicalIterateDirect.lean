module
public import SKColdOriginalOneSiteCold
public import MarkedRows

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical
namespace SKCold

/-- The physical free-line Picard limit is precisely the canonical
construction in the source. Once its article's inelastic spectral
realization and integrable mass cap have been established, neither
an independent cofinal fixed equation nor leastness is a premise.
They are exact theorems of the physical local iteration, and the
requisite time regularity follows from the actual spectral class. -/
theorem original_one_site_cold_of_spectral_picard {μ : Measure PathP}
    [IsProbabilityMeasure μ] {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 1<Γ)
    (hSpec : Transfer.Spectral (physicalLineLeast μ).val)
    (hI : Integrable (physicalLineLeast μ).val)
    (hMass : (∫ x,(physicalLineLeast μ).val x)≤1) :
    (∀ β>0, (∫ x,physicalCenteredCold prior (zero_lt_one.trans hΓ) β x)<1) ∧
    (∀ t,Tendsto (fun β : ℝ => physicalCenteredCold prior (zero_lt_one.trans hΓ) β t)
      atTop (𝓝 ((physicalLineLeast μ).val t))) ∧
    Tendsto (fun β : ℝ => ∫ x,|physicalCenteredCold prior (zero_lt_one.trans hΓ) β x-
      (physicalLineLeast μ).val x|) atTop (𝓝 0) := by
  let C := physicalLineLeast μ
  have hn := (spectral_basic hSpec).2
  obtain ⟨σ,hσ,hp,hEq⟩ := hSpec
  have hC : Continuous C.val := by
    change Continuous (physicalLineLeast μ).val
    rw [hEq]
    by_cases h0 : σ=0
    · subst σ
      rw [show line (0 : Measure ℝ) = (fun _ : ℝ => (0:ℝ)) from by
        funext x; simp only [line,integral_zero_measure]]
      exact continuous_const
    · exact continuous_line (show Inelastic σ from ⟨hp,h0⟩)
  have he : Function.Even C.val := by
    intro t
    change (physicalLineLeast μ).val (-t)=(physicalLineLeast μ).val t
    rw [hEq]
    simp only [line,abs_neg]
  have hm : AntitoneOn C.val (Ici (0:ℝ)) := by
    intro x hx y hy hxy
    apply (bath_profile (show Transfer.Spectral C.val from ⟨σ,hσ,hp,hEq⟩) hI).dec
    simpa only [abs_of_nonneg (mem_Ici.mp hx),abs_of_nonneg (mem_Ici.mp hy)] using hxy
  have hFix := physicalLineLeast_fixed prior (zero_lt_one.trans hΓ)
  have hLeast : ∀ D : ColdIterBath,(∀ t,0≤D.val t) →
      (∀ t,(physicalFreeLineUpdate μ D).val t=D.val t) → ∀ t,C.val t≤D.val t := by
    intro D hDn hDf t
    exact physicalLineLeast_le_super prior (zero_lt_one.trans hΓ) hDn (fun u => (hDf u).le) t
  exact original_one_site_cold_of_least_canonical prior hΓ hC hI he hn hm hMass hFix hLeast

end SKCold
end
#print axioms SKCold.original_one_site_cold_of_spectral_picard
