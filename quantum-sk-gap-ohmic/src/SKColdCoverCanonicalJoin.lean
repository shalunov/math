module
public import SKColdPhysicalStrictMass
public import SKColdLineLeastIdentification
public import SKColdActualCoverUpperOnly

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Winding
open scoped ENNReal Classical
namespace SKCold

/-- Literal weighted current cover after normalization, stated on its
actual response law and original free-window covariance. -/
def OriginalWeightedContinuumCover {μ : Measure PathP} [IsProbabilityMeasure μ]
    (C : ColdIterBath) : Prop :=
  ∀ β>0,∀ t∈Ioo (-(β/2)) (β/2),
    ENNReal.ofReal (physicalCyclicResponse μ β C.val t)≤
      ∑' k : ℤ,ENNReal.ofReal ((physicalFreeLineUpdate μ C).val (t+(k:ℝ)*β))

theorem physicalOriginal_cover_upper_closed {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) {C : ColdIterBath}
    (hC : Continuous C.val) (hI : Integrable C.val)
    (he : Function.Even C.val) (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hFix : ∀ t,(physicalFreeLineUpdate μ C).val t=C.val t)
    (hRaw : OriginalWeightedContinuumCover (μ:=μ) C) :
    ∀ u∈Icc (-(β/2)) (β/2),
      freeResponse (physicalLoopPrior μ β) (β/2) (periodizedBath β C.val)
        (fun y => signP y 0*signP y u)≤periodizedBath β C.val u := by
  apply physicalUncutCover_closed prior hΓ hβ hC hI he hn hm
    (periodizedBath_continuous hβ hC hI he hn hm).measurable
  intro u hu
  have hX := hRaw β hβ u hu
  have hE (k : ℤ) : ENNReal.ofReal ((physicalFreeLineUpdate μ C).val (u+(k:ℝ)*β))=
      ENNReal.ofReal (C.val (u+(k:ℝ)*β)) := congrArg ENNReal.ofReal (hFix _)
  rw [tsum_congr hE,←ENNReal.ofReal_tsum_of_nonneg (fun _ => hn _)
    (periodizedBath_summable_centered hβ hI he hn hm ⟨hu.1.le,hu.2.le⟩)] at hX
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun _ => hn _) :
    0≤periodizedBath β C.val u)).mp hX

theorem originalColdSqueezeInputs_of_weightedCover {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ColdIterBath}
    (hC : Continuous C.val) (hI : Integrable C.val)
    (he : Function.Even C.val) (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hFix : ∀ t,(physicalFreeLineUpdate μ C).val t=C.val t)
    (hLeast : ∀ D : ColdIterBath,(∀ t,0≤D.val t) →
      (∀ t,(physicalFreeLineUpdate μ D).val t=D.val t) → ∀ t,C.val t≤D.val t)
    (hRaw : OriginalWeightedContinuumCover (μ:=μ) C) :
    OriginalColdSqueezeInputs prior hΓ C.val := by
  refine ⟨physicalLineLeast_eq_of_least_fixed prior hΓ hn hFix hLeast,?_⟩
  intro β hβ u _hu
  exact physicalCircleDepthSup_upper_from_uncut prior hΓ hβ hI he hn hm
    (periodizedBath_continuous hβ hC hI he hn hm).measurable
    (physicalOriginal_cover_upper_closed prior hΓ hβ hC hI he hn hm hFix hRaw) u

end SKCold
end
#print axioms SKCold.physicalOriginal_cover_upper_closed
#print axioms SKCold.originalColdSqueezeInputs_of_weightedCover
