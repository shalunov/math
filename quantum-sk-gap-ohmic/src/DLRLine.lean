module
public import DLRBridge


/-! Bind -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

theorem kernelMapP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (t : 0 < T) (h : ℝ) : Measurable (kernelP μ T h K) :=
  Measure.measurable_of_measurable_coe _ (fun _ e => kernelMeasP a p sk hi t h e)

theorem kernelBindP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (s : 0 < S) (st : S ≤ T) (h : ℝ) (z : PathP) :
    (kernelP μ T h K z).bind (kernelP μ S h K) = kernelP μ T h K z := by
  let _ := kernelProbP a p sk hi (s.trans_le st) h z
  let j (y : PathP) := kernelProbP a p sk hi s h y
  classical
  ext E e
  rw [Measure.bind_apply e (kernelMapP a p sk hi s h).aemeasurable]
  have m : Measurable (E.indicator (1 : PathP → ℝ)) := measurable_const.indicator e
  have b (y) : |E.indicator (1 : PathP → ℝ) y| ≤ 1 := by
    rw [Set.indicator_apply];split <;> simp
  have x := kernelComposeP a p sk hi s st h z m b
  simp_rw [integral_indicator_one e] at x
  have k : Measurable (fun y => (kernelP μ S h K y).real E) :=
    (kernelMeasP a p sk hi s h e).ennreal_toReal
  have y (w) : |(kernelP μ S h K w).real E| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ E)).trans (by rw [probReal_univ])
  have d := ofReal_integral_eq_lintegral_ofReal
    (intBddP (ν:=kernelP μ T h K z) k y) (ae_of_all _ fun _ => measureReal_nonneg)
  rw [x] at d
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at d
  exact d.symm

variable [IsProbabilityMeasure ν]

theorem fromBindP (a : 0 < Γ) (p : RateP Γ μ) (sk : Spectral K) (hi : Integrable K)
    (dlr : ∀ T : ℝ, 0 < T → ν.bind (kernelP μ T h K) = ν) :
    DLRP Γ h K μ ν := by
  refine ⟨p,?_⟩
  intro T t f fm fb
  let j (y : PathP) := kernelProbP a p sk hi t h y
  have m := kernelMapP a p sk hi t h
  have pos (y) : 0 ≤ f y + 1 := by linarith [(abs_le.mp (fb y)).1]
  have c (y) : |f y + 1| ≤ 2 := by rw [abs_of_nonneg (pos y)];linarith [(abs_le.mp (fb y)).2]
  have u (z) : ENNReal.ofReal (condP μ T h K f z + 1) =
      ∫⁻ y, ENNReal.ofReal (f y + 1) ∂kernelP μ T h K z := by
    rw [← ofReal_integral_eq_lintegral_ofReal (intBddP (fm.add_const 1) c)
      (ae_of_all _ pos), integral_add (intBddP fm fb) (integrable_const _),
      kernelTestP a p sk hi t h z fm]
    simp
  have b := fun z => condBoundP proofGridP a sk hi p t h z fb
  have e : (∫ y, f y + 1 ∂ν) = ∫ z, condP μ T h K f z + 1 ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos)
      (fm.add_const 1).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z =>
        show 0 ≤ condP μ T h K f z + 1 by linarith [(abs_le.mp (b z)).1])
        ((condMeasP proofGridP sk hi T h fm).add_const 1).aestronglyMeasurable]
    simp_rw [u]
    rw [← Measure.lintegral_bind m.aemeasurable (fm.add_const 1).ennreal_ofReal.aemeasurable,
      dlr T t]
  rw [integral_add (intBddP fm fb) (integrable_const _),
    integral_add (intBddP (condMeasP proofGridP sk hi T h fm) b) (integrable_const _)] at e
  exact add_right_cancel e

end Marked
end
end

/-! Line -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

variable [IsProbabilityMeasure ν] {G : ℝ → ℝ}

theorem openFromDLR (g : Grid) (a : 0 < Γ) (p : RateP Γ μ)
    (sk : Spectral K) (hi : Integrable K) (kg : (∫ t, K t) < Γ)
    (dlr : ∀ T : ℝ, 0 < T → ν.bind (kernelP μ T h K) = ν)
    (covariance : ∀ t, G t = spinCovP ν 0 t) :
    openImpurity g Γ h K G :=
  physicalOpen g a sk hi kg ⟨μ,ν,inferInstance,inferInstance,fromBindP a p sk hi dlr,covariance⟩

theorem localFromMeasure (g : Grid) (a : 0 < Γ) (p : RateP Γ μ)
    (sk : Spectral K) (hi : Integrable K) (kg : (∫ t, K t) < Γ)
    (dlr : ∀ T : ℝ, 0 < T → ν.bind (kernelP μ T h K) = ν)
    (covariance : ∀ t, G t = spinCovP ν 0 t) (sg : Spectral G) :
    LocalInput g Γ h K G :=
  localFromOpen a sk hi kg sg (openFromDLR g a p sk hi kg dlr covariance)

end Marked
end
end


#check Marked.kernelMapP
#print axioms Marked.kernelMapP
#check Marked.kernelBindP
#print axioms Marked.kernelBindP
#check Marked.fromBindP
#print axioms Marked.fromBindP
#check Marked.openFromDLR
#print axioms Marked.openFromDLR
#check Marked.localFromMeasure
#print axioms Marked.localFromMeasure
