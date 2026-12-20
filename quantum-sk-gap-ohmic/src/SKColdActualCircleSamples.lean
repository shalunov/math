module
public import SKColdActualIterateMaps
public import SKColdCyclicMeshPrior

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Exact cancellation of the shared probability normalizer in the
conditioned original circle prior during any subsequent Gibbs tilt. -/
theorem physicalLoopPrior_ratio {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (W f : PathP → ℝ) :
    ratioP (physicalLoopPrior μ β) W f =
      ratioP μ ((physicalLoopEvent β).indicator W) f := by
  let E := physicalLoopEvent β
  let c : ℝ≥0∞ := (μ E)⁻¹
  have hc0 : c≠0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ E)
  have hcf : c≠∞ := ENNReal.inv_ne_top.mpr (physicalLoopEvent_ne_zero prior hΓ hβ)
  have hc : c.toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hc0,hcf⟩
  have hm : MeasurableSet E := physicalLoopEvent_meas β
  have hN : (fun y => (E.indicator W y)*f y)=E.indicator (fun y => W y*f y) := by
    funext y
    by_cases hy : y∈E
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,zero_mul]
  unfold ratioP
  change ((∫ y,W y*f y ∂c • μ.restrict E)/(∫ y,W y ∂c • μ.restrict E)) =
    (∫ y,E.indicator W y*f y ∂μ)/(∫ y,E.indicator W y ∂μ)
  rw [integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ hc]
  rw [hN,integral_indicator hm,integral_indicator hm]

/-- The beta-loop prior used in the iterate maps is exactly the checked
original closed Markov sampling law on every regular endpoint-to-endpoint
mesh, including arbitrary sampled bath action G. -/
theorem physicalLoopPrior_samples {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β δ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hδ : 0<δ)
    {n : ℕ} {x : Fin (n+1) → ℝ} (hx : regular δ x)
    (hLeft : x 0= -β/2) (hRight : x (Fin.last n)=β/2) (G f : Spins n → ℝ) :
    ratioP (physicalLoopPrior μ β) (fun y => Real.exp (G (sampleP x y)))
      (fun y => f (sampleP x y)) =
      (∑ a : Spins n,closedMeshGibbsWeight Γ δ G a*f a) /
        (∑ a : Spins n,closedMeshGibbsWeight Γ δ G a) := by
  rw [physicalLoopPrior_ratio prior hΓ hβ]
  have hMask : (physicalLoopEvent β).indicator (fun y => Real.exp (G (sampleP x y))) =
      fun y => closingMask (sampleP x y)*Real.exp (G (sampleP x y)) := by
    funext y
    have hsample : (sampleP x y) 0=(sampleP x y) (Fin.last n) ↔ y∈physicalLoopEvent β := by
      change bitP y (x 0)=bitP y (x (Fin.last n)) ↔ bitP y (-β/2)=bitP y (β/2)
      rw [hLeft,hRight]
    by_cases hy : y∈physicalLoopEvent β
    · rw [Set.indicator_of_mem hy,closingMask,if_pos (hsample.mpr hy),one_mul]
    · rw [Set.indicator_of_notMem hy,closingMask,if_neg (hsample.not.mpr hy),zero_mul]
  rw [hMask]
  exact cyclic_mesh_exact_prior prior hδ hx G f

end SKCold
end
#print axioms SKCold.physicalLoopPrior_ratio
#print axioms SKCold.physicalLoopPrior_samples
