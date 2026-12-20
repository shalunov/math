module

public import SKR102MarkedGaussianBatchJoin

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ}

/-- Literal marked retained histogram and common field are equal in
every tested arity, once the actual deleted-panel representation is
proved on the same weak convergent marked sequence. The asserted
common Gaussian field is constructed, not a matching hypothesis. -/
theorem r102_marked_original_common_field (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {M : ℕ→ℕ} {Λ : JointPanels} {ρ : ProbabilityMeasure CloneRetained}
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint))
    (w : ∀ d (F : PinPanel d→ᵇ ℝ),
      (∫ A,F A ∂(Λ d).toMeasure)=
      ∫ ω,∫ x,F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure)
    (a : ∀ᵐ ω ∂ξ.toMeasure,∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b) :
    ∃ (μ : ProbabilityMeasure (ℕ→ℝ)) (Y : (ℕ→ℝ)→GramPoint→ℝ),
      Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ.toMeasure Y) ∧
      ∀ d m (r : Fin d↪ℕ) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ), (∀ B,|F B|≤1) →
        (∫ x,finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure) =
          ∫ ω,∫ g,r102MarkedRandomConditionalGain Γ hb K ω (Y g) l F
            ∂μ.toMeasure ∂ξ.toMeasure := by
  obtain ⟨μ,Y,q,t,s⟩ := r102_marked_deleted_evaluation hg hb K Λ ξ w a
  refine ⟨μ,Y,q,t,?_⟩
  intro d m r l F b
  exact tendsto_nhds_unique (r102_marked_exact_joint_limit hg hb K hn hΛ hρ r l F b) (s d m l F b)

#print axioms SK.r102_marked_original_common_field
end SK
