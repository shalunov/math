module
public import SKColdPicardMarkedCanonical
public import SKColdPhysicalCyclicReflection

@[expose] public section
noncomputable section
open MeasureTheory Marked
open scoped Classical
namespace SKCold

/-- The remaining finite original Feynman–Kac obligation can be stated
at strictly positive interior lag only. Exact reflection of the physical
conditioned loop supplies the negative half; the actual original Gibbs
spin lag uses |t|. Neither coincident nor seam marks are premises. -/
theorem canonicalPicardMarkedGibbsGate_of_positive_exact_trace
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ)
    (h : ∀ (σ : ProbabilityMeasure ℝ) (n : ℕ),
      ((∀ᵐ w ∂(σ : Measure ℝ),0<w) ∧ Integrable (fun w=>2/w) (σ : Measure ℝ) ∧
        (∫ w,2/w ∂(σ : Measure ℝ))<Γ) →
      ∀ β>0, ∀ t>0, t<β/2 →
        physicalCyclicResponse μ β (SKFock.bareTime (σ : Measure ℝ) n) t=
          (canonicalPicardExactFrame (σ : Measure ℝ) Γ n).gibbsSpinLag β t) :
    CanonicalPicardMarkedGibbsGate μ Γ := by
  apply canonicalPicardMarkedGibbsGate_of_exact_trace
  intro σ n hσ β hβ t ht hT
  rcases lt_trichotomy t 0 with hn|he|hp
  · obtain ⟨hpos,hI,hS⟩ := hσ
    have hMass : (σ : Measure ℝ).real Set.univ=1 := probReal_univ
    obtain ⟨hC,hInt,hE,hN,hM,_⟩ :=
      SKFock.canonicalCutoffColdBath_exact (σ : Measure ℝ) hpos hMass hI Γ hS n
    have hR := physicalCyclicResponse_interior_even prior hΓ hβ hC hInt hE hN hM hT
    have hP := h σ n ⟨hpos,hI,hS⟩ β hβ (-t) (neg_pos.mpr hn) (by simpa only [abs_of_neg hn] using hT)
    exact hR.trans (hP.trans (by unfold SKFock.CutoffGround.gibbsSpinLag; rw [abs_neg]))
  · subst t
    simp at ht
  · exact h σ n hσ β hβ t hp (by simpa only [abs_of_pos hp] using hT)

end SKCold
end
#print axioms SKCold.canonicalPicardMarkedGibbsGate_of_positive_exact_trace
