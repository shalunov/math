module
public import SKColdPhysicalMinimal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical
namespace SKCold

/-- Exact canonical-identification adapter from the physical least-fixed
characterization, rather than an equality supplied by fiat. Both users
must refer to the same zero-field cofinal open update. -/
theorem physicalLineLeast_eq_of_least_fixed {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ColdIterBath}
    (hCn : ∀ t,0≤C.val t) (hCfix : ∀ t,(physicalFreeLineUpdate μ C).val t=C.val t)
    (hCleast : ∀ D : ColdIterBath,(∀ t,0≤D.val t) →
      (∀ t,(physicalFreeLineUpdate μ D).val t=D.val t) → ∀ t,C.val t≤D.val t)
    (t : ℝ) : physicalLineDepthSup (μ:=μ) t=C.val t := by
  apply le_antisymm
  · exact physicalLineLeast_le_super prior hΓ hCn (fun u => (hCfix u).le) t
  · exact hCleast (physicalLineLeast μ)
      (depthSupBath_nonneg _ (physicalFreeLineIter_nonneg prior hΓ))
      (physicalLineLeast_fixed prior hΓ) t

end SKCold
end
#print axioms SKCold.physicalLineLeast_eq_of_least_fixed
