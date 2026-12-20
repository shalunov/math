module

public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

private noncomputable def wardClip (p : ℕ) (R : ℝ) (hR : 0<R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun w => min (|w|^p) (R^p),by fun_prop⟩ (R^p)
    (fun x y => by
      change dist (min (|x|^p) (R^p)) (min (|y|^p) (R^p))≤R^p
      rw [Real.dist_eq,abs_le]
      have hN (v : ℝ) : 0≤min (|v|^p) (R^p) :=
        le_min (pow_nonneg (abs_nonneg _) _) (pow_nonneg hR.le _)
      exact ⟨by linarith [hN x,min_le_right (|y|^p) (R^p)],
        by linarith [hN y,min_le_right (|x|^p) (R^p)]⟩)

private theorem wardClip_integral_error (μ : ProbabilityMeasure ℝ) (p : ℕ)
    {R B : ℝ} (hR : 0<R) (hB : 0≤B)
    (hU : (∫⁻ w, ENNReal.ofReal (|w|^(p+1)) ∂(μ : Measure ℝ))≤ENNReal.ofReal B) :
    dist (∫ w, |w|^p ∂(μ : Measure ℝ)) (∫ w, wardClip p R hR w ∂(μ : Measure ℝ))≤B/R := by
  let φ := wardClip p R hR
  have hMeas (k : ℕ) : Measurable (fun w : ℝ => |w|^k) := by fun_prop
  have hNon (k : ℕ) : 0 ≤ᵐ[(μ : Measure ℝ)] (fun w : ℝ => |w|^k) :=
    Eventually.of_forall (fun w => pow_nonneg (abs_nonneg w) k)
  have hIq : Integrable (fun w : ℝ => |w|^(p+1)) (μ : Measure ℝ) :=
    (lintegral_ofReal_ne_top_iff_integrable (hMeas _).aestronglyMeasurable (hNon _)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU)
  have hu : (∫ w, |w|^(p+1) ∂(μ : Measure ℝ))≤B := by
    rwa [← ofReal_integral_eq_lintegral_ofReal hIq (hNon _),ENNReal.ofReal_le_ofReal_iff hB] at hU
  have hTail (w : ℝ) : |w|^p ≤ φ w+|w|^(p+1)/R := by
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
  have hiφ := φ.integrable (μ : Measure ℝ)
  have hIp : Integrable (fun w : ℝ => |w|^p) (μ : Measure ℝ) := by
    refine (hiφ.add (hIq.div_const R)).mono' (hMeas _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hTail w
  have hlow := integral_mono hiφ hIp (fun w => min_le_left (|w|^p) (R^p))
  have hup := integral_mono hIp (hiφ.add (hIq.div_const R)) hTail
  change (∫ w, |w|^p ∂(μ : Measure ℝ)) ≤
    ∫ w, φ w + |w|^(p+1)/R ∂(μ : Measure ℝ) at hup
  rw [integral_add hiφ (hIq.div_const R),integral_div] at hup
  change dist (∫ w, |w|^p ∂(μ : Measure ℝ)) (∫ w, φ w ∂(μ : Measure ℝ))≤B/R
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith [div_le_div_of_nonneg_right hu hR.le]

/-- Under a uniform next absolute moment, weak convergence of actual
frequency laws gives convergence of the unconstrained lower moment.
Unlike lower semicontinuity, this also excludes loss through infinity. -/
theorem weak_abs_moment_tendsto_of_next_cap (p : ℕ)
    {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hWeak : Tendsto ν atTop (𝓝 μ)) (B : ℝ) (hB : 0≤B)
    (hU : ∀ n, (∫⁻ w, ENNReal.ofReal (|w|^(p+1)) ∂(ν n : Measure ℝ))≤ENNReal.ofReal B) :
    Tendsto (fun n => ∫ w, |w|^p ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ w, |w|^p ∂(μ : Measure ℝ))) := by
  have hUμ : (∫⁻ w, ENNReal.ofReal (|w|^(p+1)) ∂(μ : Measure ℝ))≤ENNReal.ofReal B :=
    (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (show Continuous (fun w : ℝ => |w|^(p+1)) by fun_prop)
      (fun w => pow_nonneg (abs_nonneg w) _)
      (fun _ hGo => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hGo)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hU).frequently)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := (4*(B+1))/ε
  have hR : 0<R := div_pos (by linarith) hε
  let φ := wardClip p R hR
  have hTail : B/R≤ε/4 := by
    apply (div_le_iff₀ hR).mpr
    change B ≤ ε/4*(4*(B+1)/ε)
    rw [show ε/4*(4*(B+1)/ε)=B+1 by field_simp [hε.ne']]
    linarith
  have hClip := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) φ
  filter_upwards [Metric.tendsto_nhds.mp hClip (ε/2) (by linarith)] with n hn
  let a := ∫ w, |w|^p ∂(ν n : Measure ℝ)
  let aR := ∫ w, φ w ∂(ν n : Measure ℝ)
  let b := ∫ w, |w|^p ∂(μ : Measure ℝ)
  let bR := ∫ w, φ w ∂(μ : Measure ℝ)
  have ha : dist a aR≤B/R := wardClip_integral_error (ν n) p hR hB (hU n)
  have hb : dist bR b≤B/R := (dist_comm bR b).trans_le (wardClip_integral_error μ p hR hB hUμ)
  change dist a b<ε
  calc
    _ ≤ dist a aR + dist aR b := dist_triangle .. 
    _ ≤ dist a aR + (dist aR bR + dist bR b) := add_le_add le_rfl (dist_triangle ..)
    _ < _ := by linarith

end SKFock

#print axioms SKFock.weak_abs_moment_tendsto_of_next_cap
