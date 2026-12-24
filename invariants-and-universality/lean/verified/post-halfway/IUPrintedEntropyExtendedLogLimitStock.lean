module
public import IUPrintedEntropyRegularizedMinStock
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

def entropyEps (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem entropyEps_pos (n : ℕ) : 0<entropyEps n := by unfold entropyEps; positivity

theorem entropyEps_le_one (n : ℕ) : entropyEps n≤1 := by
  unfold entropyEps
  exact div_le_one (by positivity) |>.mpr (by have h := Nat.cast_nonneg (α:=ℝ) n; linarith)

theorem entropyEps_antitone : Antitone entropyEps := by
  intro i j hij
  unfold entropyEps
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  gcongr

theorem entropyEps_tendsto_zero : Tendsto entropyEps atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)
  simpa only [Nat.cast_add_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)

def extendedLogLoss (x : ℝ) : ℝ≥0∞ :=
  if 0<x then ENNReal.ofReal (-Real.log x) else ∞

theorem extendedLogLoss_measurable : Measurable extendedLogLoss := by
  unfold extendedLogLoss
  exact (Real.measurable_log.neg.ennreal_ofReal).ite (measurableSet_lt measurable_const measurable_id)
    measurable_const

theorem regularizedScalar_tendsto_extended {x : ℝ} (hx : 0≤x) :
    Tendsto (fun n => ENNReal.ofReal (regularizedLogLoss (entropyEps n) x))
      atTop (𝓝 (extendedLogLoss x)) := by
  rcases hx.eq_or_lt with e|hp
  · subst x
    have hE : extendedLogLoss 0 = ∞ := by simp [extendedLogLoss]
    rw [hE]
    have hNat : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hL := ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp hNat)
    apply hL.congr
    intro n
    have he0 := entropyEps_pos n
    have hE : (1+entropyEps n)/entropyEps n=(n:ℝ)+2 := by
      unfold entropyEps
      field_simp; ring
    change ENNReal.ofReal (Real.log ((n:ℝ)+2)) =
      ENNReal.ofReal (Real.log (1+entropyEps n)-Real.log (0+entropyEps n))
    rw [← hE,zero_add,Real.log_div (by linarith : (1+entropyEps n)≠0) he0.ne']
  · rw [extendedLogLoss,ite_eq_left hp]
    have h₁ : Tendsto (fun n => Real.log (1+entropyEps n)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp (by
        simpa only [add_zero] using entropyEps_tendsto_zero.const_add (1:ℝ))
    have h₂ : Tendsto (fun n => Real.log (x+entropyEps n)) atTop (𝓝 (Real.log x)) :=
      (Real.continuousAt_log hp.ne').tendsto.comp (by
        simpa only [add_zero] using entropyEps_tendsto_zero.const_add x)
    have hl : Tendsto (fun n=>regularizedLogLoss (entropyEps n) x) atTop (𝓝 (-Real.log x)) := by
      simpa only [regularizedLogLoss,Real.log_one,zero_sub] using h₁.sub h₂
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def entropyLogIntegral (a : EntropyL1 π) : ℝ≥0∞ :=
  ∫⁻ x, extendedLogLoss (a x) ∂π

omit [IsProbabilityMeasure π] in
theorem entropyLogIntegral_pos_ae {a : EntropyL1 π} (hf : entropyLogIntegral π a ≠ ∞) :
    ∀ᵐ x ∂π, 0<a x := by
  have h := ae_lt_top' (extendedLogLoss_measurable.comp_aemeasurable (Lp.aestronglyMeasurable a).aemeasurable) hf
  filter_upwards [h] with x hx
  by_contra! hh
  simp [extendedLogLoss,not_lt_of_ge hh] at hx

theorem entropyLogIntegral_tendsto_regularized {a : EntropyL1 π} (ha : a∈entropyUnitInterval π) :
    Tendsto (fun n => ENNReal.ofReal (regularizedLogIntegral π (entropyEps n) a))
      atTop (𝓝 (entropyLogIntegral π a)) := by
  let g (n : ℕ) (x : X) := regularizedLogLoss (entropyEps n) (a x)
  have hi (n : ℕ) : Integrable (g n) π := regularizedLogLoss_integrable π (entropyEps_pos n) ha
  have ha' := (entropyUnitInterval_iff π a).mp ha
  have hI (n : ℕ) : ENNReal.ofReal (regularizedLogIntegral π (entropyEps n) a) =
      ∫⁻ x, ENNReal.ofReal (g n x) ∂π :=
    ofReal_integral_eq_lintegral_ofReal (hi n) (ha'.mono fun _ hx =>
      regularizedLogLoss_nonneg (entropyEps_pos n) hx.1 hx.2)
  simp_rw [hI]
  unfold entropyLogIntegral
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun n => (hi n).aemeasurable.ennreal_ofReal
  · filter_upwards [ha'] with x hx i j hij
    exact ENNReal.ofReal_le_ofReal (regularizedLogLoss_antitone_eps (entropyEps_pos j)
      (entropyEps_antitone hij) hx.1 hx.2)
  · exact ha'.mono fun _ hx => regularizedScalar_tendsto_extended hx.1

theorem entropyLogIntegral_eq_iSup {a : EntropyL1 π} (ha : a∈entropyUnitInterval π) :
    entropyLogIntegral π a = ⨆ n, ENNReal.ofReal (regularizedLogIntegral π (entropyEps n) a) := by
  have hm : Monotone fun n => ENNReal.ofReal (regularizedLogIntegral π (entropyEps n) a) := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    exact integral_mono_ae
      (regularizedLogLoss_integrable π (entropyEps_pos i) ha)
      (regularizedLogLoss_integrable π (entropyEps_pos j) ha)
      ((entropyUnitInterval_iff π a).mp ha |>.mono fun _ hx =>
        regularizedLogLoss_antitone_eps (entropyEps_pos j) (entropyEps_antitone hij) hx.1 hx.2)
  exact tendsto_nhds_unique (entropyLogIntegral_tendsto_regularized π ha) (tendsto_atTop_iSup hm)

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropyLogIntegral_eq_iSup
