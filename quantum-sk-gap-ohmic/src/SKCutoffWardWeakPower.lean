module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

private noncomputable def clippedAbsPower (p : ℕ) (R : ℝ) (hR : 0<R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun w => min (|w|^p) (R^p),by fun_prop⟩ (R^p)
    (fun x y => by
      change dist (min (|x|^p) (R^p)) (min (|y|^p) (R^p))≤R^p
      rw [Real.dist_eq,abs_le]
      have hN (v : ℝ) : 0≤min (|v|^p) (R^p) :=
        le_min (pow_nonneg (abs_nonneg _) _) (pow_nonneg hR.le _)
      exact ⟨by linarith [hN x,min_le_right (|y|^p) (R^p)],
        by linarith [hN y,min_le_right (|x|^p) (R^p)]⟩)

private theorem clippedAbsPower_tail (p : ℕ) {R : ℝ} (hR : 0<R) (w : ℝ) :
    |w|^p≤clippedAbsPower p R hR w + |w|^(p+1)/R := by
  change |w|^p ≤ min (|w|^p) (R^p)+|w|^(p+1)/R
  by_cases h : |w|≤R
  · rw [min_eq_left (pow_le_pow_left₀ (abs_nonneg _) h p)]
    exact le_add_of_nonneg_right (div_nonneg (pow_nonneg (abs_nonneg _) _) hR.le)
  · have h : R≤|w| := le_of_not_ge h
    rw [min_eq_right (pow_le_pow_left₀ hR.le h p)]
    have hM : |w|^p≤|w|^(p+1)/R := by
      apply (le_div_iff₀ hR).mpr
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg _) _)
    exact hM.trans (le_add_of_nonneg_left (pow_nonneg hR.le _))

private theorem integrable_absPower_of_cap (μ : Measure ℝ) (p : ℕ) (B : ℝ)
    (hb : (∫⁻ w, ENNReal.ofReal (|w|^p) ∂μ)≤ENNReal.ofReal B) :
    Integrable (fun w : ℝ => |w|^p) μ := by
  have hC : Continuous (fun w : ℝ => |w|^p) := by fun_prop
  exact (lintegral_ofReal_ne_top_iff_integrable hC.measurable.aestronglyMeasurable
    (Eventually.of_forall (fun w => pow_nonneg (abs_nonneg w) p))).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)

private theorem integral_absPower_eq_of_cap (μ : Measure ℝ) (p : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : (∫⁻ w, ENNReal.ofReal (|w|^p) ∂μ)=ENNReal.ofReal B) :
    (∫ w, |w|^p ∂μ)=B := by
  have hi := integrable_absPower_of_cap μ p B hb.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    (fun w => pow_nonneg (abs_nonneg w) p))] at hb
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun w => pow_nonneg (abs_nonneg w) p)) hB).mp hb

private theorem integral_absPower_le_of_cap (μ : Measure ℝ) (p : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : (∫⁻ w, ENNReal.ofReal (|w|^p) ∂μ)≤ENNReal.ofReal B) :
    (∫ w, |w|^p ∂μ)≤B := by
  have hi := integrable_absPower_of_cap μ p B hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    (fun w => pow_nonneg (abs_nonneg w) p))] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hb

/-- Weak convergence cannot lose a prescribed lower moment under a finite
uniform bound on the next absolute moment. The target lower cap can come
from ordinary lower semicontinuity; the reverse bound is the new UI step. -/
theorem weak_limit_exact_lower_abs_moment (p : ℕ) {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hWeak : Tendsto ν atTop (𝓝 μ))
    (m B : ℝ) (hm : 0≤m) (hB : 0≤B)
    (hmν : ∀ n, (∫⁻ w, ENNReal.ofReal (|w|^p) ∂(ν n : Measure ℝ))=ENNReal.ofReal m)
    (hU : ∀ n, (∫⁻ w, ENNReal.ofReal (|w|^(p+1)) ∂(ν n : Measure ℝ))≤ENNReal.ofReal B)
    (hmμ : (∫⁻ w, ENNReal.ofReal (|w|^p) ∂(μ : Measure ℝ))≤ENNReal.ofReal m) :
    (∫⁻ w, ENNReal.ofReal (|w|^p) ∂(μ : Measure ℝ))=ENNReal.ofReal m := by
  have hiμ := integrable_absPower_of_cap (μ : Measure ℝ) p m hmμ
  let L := ∫ w, |w|^p ∂(μ : Measure ℝ)
  have hApprox (R : ℝ) (hR : 0<R) : m-B/R≤L := by
    let φ := clippedAbsPower p R hR
    have hNe (n : ℕ) : m-B/R≤∫ w, φ w ∂(ν n : Measure ℝ) := by
      have hp := integrable_absPower_of_cap (ν n : Measure ℝ) p m (hmν n).le
      have hq := integrable_absPower_of_cap (ν n : Measure ℝ) (p+1) B (hU n)
      have hiφ := φ.integrable (ν n : Measure ℝ)
      have he := integral_absPower_eq_of_cap (ν n : Measure ℝ) p m hm (hmν n)
      have hu := integral_absPower_le_of_cap (ν n : Measure ℝ) (p+1) B hB (hU n)
      have hpoint := integral_mono hp (hiφ.add (hq.div_const R)) (clippedAbsPower_tail p hR)
      change (∫ w, |w|^p ∂(ν n : Measure ℝ)) ≤
        ∫ w, φ w + |w|^(p+1)/R ∂(ν n : Measure ℝ) at hpoint
      rw [integral_add hiφ (hq.div_const R),integral_div,he] at hpoint
      linarith [div_le_div_of_nonneg_right hu hR.le]
    have hConv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) φ
    have hlo := le_of_tendsto_of_tendsto' tendsto_const_nhds hConv hNe
    exact hlo.trans (integral_mono (φ.integrable (μ : Measure ℝ)) hiμ (fun w => min_le_left ..))
  have hmL : m≤L := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let R := (B+1)/ε
    have hR : 0<R := div_pos (by linarith) hε
    have hE : B/R≤ε := by
      apply (div_le_iff₀ hR).mpr
      change B≤ε*((B+1)/ε)
      rw [mul_div_cancel₀ _ hε.ne']
      linarith
    linarith [hApprox R hR]
  apply le_antisymm hmμ
  rw [← ofReal_integral_eq_lintegral_ofReal hiμ (Eventually.of_forall
    (fun w => pow_nonneg (abs_nonneg w) p))]
  exact ENNReal.ofReal_le_ofReal hmL

end SKFock

#print axioms SKFock.weak_limit_exact_lower_abs_moment
