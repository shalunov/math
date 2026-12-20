module
public import SKSpectralKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

variable {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
variable {f : X → SpectrumP}

def mixture (P : Measure X) [IsProbabilityMeasure P] (f : X → SpectrumP)
    (h : AEMeasurable (fun x => (f x : Measure ℝ)) P) : SpectrumP :=
  ⟨P.bind (fun x => (f x : Measure ℝ)),⟨by
    rw [Measure.bind_apply MeasurableSet.univ h]
    simp⟩⟩

theorem mixture_support (h : AEMeasurable (fun x => (f x : Measure ℝ)) P)
    (hs : ∀ᵐ x ∂P, NonnegFreq (f x)) : NonnegFreq (mixture P f h) := by
  change ∀ᵐ x ∂P.bind (fun y => (f y : Measure ℝ)), 0 ≤ x
  rw [ae_iff,Measure.bind_apply (show MeasurableSet {x : ℝ | ¬0 ≤ x} from measurableSet_Ici.compl) h]
  exact (lintegral_congr_ae (hs.mono fun x hx => ae_iff.mp hx)).trans (lintegral_zero)

theorem thermal_integrable (hb : 0 < β) (ht : t ∈ Icc 0 β) (h : NonnegFreq ν) :
    Integrable (thermal β t) (ν : Measure ℝ) := by
  apply Integrable.of_bound (thermal_kernel_cont β t).aestronglyMeasurable 1
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (thermal_unit hb ht hx).1]
  exact (thermal_unit hb ht hx).2

theorem mixture_lag (hb : 0 < β) (ht : t ∈ Icc 0 β)
    (h : AEMeasurable (fun x => (f x : Measure ℝ)) P)
    (hs : ∀ᵐ x ∂P, NonnegFreq (f x)) :
    thermalLag β (mixture P f h) t = ∫ x, thermalLag β (f x) t ∂P := by
  have a (m : Measure ℝ) : (∫ u, thermal β t u ∂m) =
      (∫⁻ u, ENNReal.ofReal (thermal β t u) ∂m).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => by
      change 0 ≤ thermal β t u;unfold thermal;positivity)
      (thermal_kernel_cont β t).aestronglyMeasurable
  have b := (thermal_kernel_cont β t).measurable.ennreal_ofReal
  simp only [thermalLag,mixture,ProbabilityMeasure.coe_mk,a]
  rw [Measure.lintegral_bind h b.aemeasurable]
  symm
  exact integral_toReal
    ((Measure.measurable_lintegral b).comp_aemeasurable h)
    (hs.mono fun x hx => (thermal_integrable hb ht hx).lintegral_lt_top)

def meanSpectrum (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :=
  mixture (disorder n) (orderedSpectrum hn Γ β) (ordered_spectrum_meas hn Γ hb).aemeasurable

theorem mean_support (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :
    NonnegFreq (meanSpectrum hn Γ hb) :=
  mixture_support _ (Eventually.of_forall fun _ => spectrum_support hn _ _ _)

theorem pair_mean (hn : 0 < n) (Γ : ℝ) (hb : 0 < β) :
    (meanSpectrum hn Γ hb : Measure ℝ) =
      (bondLaw n).bind (fun J => physical J Γ β) := by
  have h : Measurable (fun J : Bonds n => physical J Γ β) :=
    kernel_meas (bond_spectrum_cont hn Γ hb)
  ext s hs
  change ((disorder n).bind (fun g => (orderedSpectrum hn Γ β g : Measure ℝ))) s = _
  rw [Measure.bind_apply hs (ordered_spectrum_meas hn Γ hb).aemeasurable,
    Measure.bind_apply hs h.aemeasurable,← original_law]
  erw [lintegral_map
      ((Measure.measurable_coe hs).comp h) (measurable_pi_lambda _ coupling_meas)]
  simp_rw [original_spectrum];rfl

theorem mean_lag (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (ht : t ∈ Icc 0 β) :
    thermalLag β (meanSpectrum hn Γ hb) t =
      ∫ g : Sample n, (∫ p, Q p 0 t ∂gibbsLoops (energy g) Γ β) ∂disorder n := by
  rw [meanSpectrum,mixture_lag (f := orderedSpectrum hn Γ β) hb ht _ (Eventually.of_forall fun _ => spectrum_support hn _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun _ => actual_path_lag hn _ hg ht)

-- REPORTS
end SK
end
end
#check SK.mixture_support
#print axioms SK.mixture_support
#check SK.thermal_integrable
#print axioms SK.thermal_integrable
#check SK.mixture_lag
#print axioms SK.mixture_lag
#check SK.mean_support
#print axioms SK.mean_support
#check SK.pair_mean
#print axioms SK.pair_mean
#check SK.mean_lag
#print axioms SK.mean_lag
