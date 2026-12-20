module

public import SKNativePhysicalDeficitStieltjes
public import SKColdOriginalPicardGate
public import SKFockPhysicalFixedPointThirdWard
public import SKNativeThresholdCap

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped ENNReal Classical
namespace SKCold

/-- For the literal original canonical least line at every g>1 with
an actual cap, the probability, exact second/third Ward, and continuum
proper Schur law now follow without any unproved marked-FK input.
The fifth Ward is a separate theorem and is not a premise here. -/
theorem original_capped_line_stieltjes_second_third
    {m : Measure PathP} [IsProbabilityMeasure m] {Γ : ℝ}
    (prior : RateP Γ m) (hΓ : 1<Γ) (hc : CappedPhysicalLine m) :
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast m).val,
      (∫⁻ w,ENNReal.ofReal (w^2) ∂(s.law : Measure ℝ))=ENNReal.ofReal (4*Γ^2) ∧
      2*(∫ w,w^3 ∂(s.law : Measure ℝ))=
        4*Γ^2*(2*∫ w,w ∂(s.law : Measure ℝ))+
          16*Γ^2*(∫ t,((physicalLineLeast m).val t)^2) ∧
      ∃ σ : Measure ℝ,IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
        ∀ z : ℝ,0≤z →
          let S := SKFock.selfBathAxis (s.law : Measure ℝ) z
          (∫ w,w^2/(w^2+z) ∂σ)=S/(1+S^2) := by
  let K := physicalLineLeast m
  have hg : 0<Γ := zero_lt_one.trans hΓ
  have hFK := canonicalPicardMarkedGibbsGate_original prior hg
  have hStrict : (∫ t,K.val t)<Γ := hc.2.trans_lt hΓ
  have hFix := physicalLineLeast_fixed prior hg
  obtain ⟨_,u,_,_,_,_,_,_⟩ :=
    physicalCanonicalPicard_cone_cap_of_marked_fock prior hΓ K
      (physicalLineLeast_nonneg prior hg) hc.1 hc.2 (fun t=>(hFix t).le) hFK
  obtain ⟨s,h₂,h₃⟩ := physicalFixedPoint_second_third_ward_of_marked_fock
    prior hg K u hc.1 hStrict hFix hFK
  exact ⟨s,h₂,h₃,physical_fixedPoint_proper_stieltjes_of_marked_fock prior hg K s hc.1 hStrict hFix hFK⟩

end SKCold
#print axioms SKCold.original_capped_line_stieltjes_second_third
