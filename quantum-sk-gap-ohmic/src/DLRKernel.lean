module
public import DLRCompatibility


/-! Kernel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

def kernelP (μ : Measure PathP) (T h : ℝ) (K : ℝ → ℝ) (z : PathP) : Measure PathP :=
  (μ.withDensity (fun y => ENNReal.ofReal (lineWtP T h K z y / normP μ T h K z))).map
    (glueP T z)

theorem fixedGlueP (T : ℝ) (z : PathP) : Measurable (glueP T z) :=
  (glueMeas T).comp (measurable_const.prodMk measurable_id)

theorem kernelProbP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (t : 0 < T) (h : ℝ) (z : PathP) : IsProbabilityMeasure (kernelP μ T h K z) := by
  have d := normPosP proofGridP a sk hi p t h z
  constructor
  rw [kernelP,Measure.map_apply (fixedGlueP _ _) MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((wtInt proofGridP sk hi T h z).div_const _)
      (ae_of_all _ fun y => div_nonneg (wtNN _ _ _ _ _) d.le),integral_div]
  change ENNReal.ofReal (normP μ T h K z / normP μ T h K z) = 1
  rw [div_self d.ne',ENNReal.ofReal_one]

theorem kernelTestP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (t : 0 < T) (h : ℝ) (z : PathP) {f : PathP → ℝ} (m : Measurable f) :
    (∫ y, f y ∂kernelP μ T h K z) = condP μ T h K f z := by
  have d := normPosP proofGridP a sk hi p t h z
  have v : Measurable (fun y => ENNReal.ofReal (lineWtP T h K z y / normP μ T h K z)) :=
    ((((wtMeas proofGridP sk hi T h).comp
      (measurable_const.prodMk measurable_id))).div_const _).ennreal_ofReal
  rw [kernelP,integral_map (fixedGlueP _ _).aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul v (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    condP,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (div_nonneg (wtNN _ _ _ _ _) d.le),smul_eq_mul,div_mul_eq_mul_div]

theorem kernelMeasP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (t : 0 < T) (h : ℝ) {E : Set PathP} (e : MeasurableSet E) :
    Measurable (fun z => kernelP μ T h K z E) := by
  have b : Measurable (E.indicator (1 : PathP → ℝ)) := measurable_const.indicator e
  have eq (z) : kernelP μ T h K z E =
      ENNReal.ofReal (condP μ T h K (E.indicator 1) z) := by
    let _ := kernelProbP a p sk hi t h z
    rw [← kernelTestP a p sk hi t h z b,integral_indicator_one e,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [eq]
  exact (condMeasP proofGridP sk hi T h b).ennreal_ofReal

theorem kernelComposeP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (st : S ≤ T) (h : ℝ) (z : PathP) {f : PathP → ℝ} {c : ℝ}
    (m : Measurable f) (b : ∀ y, |f y| ≤ c) :
    (∫ y, (∫ x, f x ∂kernelP μ S h K y) ∂kernelP μ T h K z) =
      ∫ y, f y ∂kernelP μ T h K z := by
  simp_rw [kernelTestP a p sk hi s h _ m]
  rw [kernelTestP a p sk hi (s.trans_le st) h z (condMeasP proofGridP sk hi _ _ m),
    kernelTestP a p sk hi (s.trans_le st) h z m,specificationP a p sk hi s st h m b]

end Marked
end
end


#check Marked.fixedGlueP
#print axioms Marked.fixedGlueP
#check Marked.kernelProbP
#print axioms Marked.kernelProbP
#check Marked.kernelTestP
#print axioms Marked.kernelTestP
#check Marked.kernelMeasP
#print axioms Marked.kernelMeasP
#check Marked.kernelComposeP
#print axioms Marked.kernelComposeP
