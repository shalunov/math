module
public import SKGaussLaplaceSlope

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace SK.ScalarCascade

def tiltedStat (v : ℝ≥0) (w f : ℝ→ℝ) (x : ℝ) : ℝ :=
  (∫ y, w y * f y ∂gaussianReal x v) / (∫ y, w y ∂gaussianReal x v)

def tiltedCovMean (v : ℝ≥0) (w f : ℝ→ℝ) (x : ℝ) : ℝ :=
  tiltedStat v w (fun y=>y * f y) x -
    tiltedStat v w id x * tiltedStat v w f x

theorem tilted_to_lap {v : ℝ≥0} (hv : v ≠ 0) (w f : ℝ→ℝ) (x : ℝ) :
    tiltedStat v w f x =
      lap v (fun y=>w y * f y) (x/(v:ℝ)) / lap v w (x/(v:ℝ)) := by
  rw [tiltedStat,gaussian_location_integral hv,gaussian_location_integral hv]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem lap_pos {v : ℝ≥0} {w : ℝ→ℝ} (hw : Measurable w) (hpos : ∀ y, 0 < w y)
    (c a : ℝ) (ha : 0 ≤ a) (hcap : ∀ y, |w y|≤Real.exp (c+a * |y|)) (t : ℝ) :
    0 < lap v w t := by
  unfold lap
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y=>
    (mul_pos (Real.exp_pos (t*y)) (hpos y)).le) (lap_int hw c a ha hcap t)).2
  rw [show Function.support (fun y=>Real.exp (t*y)*w y)=univ from
    Set.eq_univ_of_forall fun y=> (mul_pos (Real.exp_pos _) (hpos y)).ne',measure_univ]
  exact zero_lt_one

/-- Exact last-gap score. With terminal tilt w=e^(A g) and f=g',
    this is Cov_x(Y,m(Y)) = Δ u_r(x), where u_r is the derivative
    of the actual conditional mean. The formula includes A=0
    and does not assume the cavity or endpoint contact identities. -/
theorem tilted_mean_deriv {v : ℝ≥0} (hv : v ≠ 0) {w f : ℝ→ℝ}
    (hw : Measurable w) (hf : Measurable f) (hpos : ∀ y, 0 < w y)
    (c a : ℝ) (ha : 0 ≤ a) (hc : ∀ y, |w y|≤Real.exp (c+a * |y|))
    (hfc : ∀ y, |f y| ≤ 1) (x : ℝ) :
    HasDerivAt (tiltedStat v w f) (tiltedCovMean v w f x/(v:ℝ)) x := by
  let t := x/(v:ℝ)
  let W := fun y=>w y * f y
  have hW : Measurable W := hw.mul hf
  have hWc (y : ℝ) : |W y| ≤ Real.exp (c+a* |y|) := by
    change |w y * f y| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hfc y)).trans (hc y)
  have hB := lap_pos (v:=v) hw hpos c a ha hc t
  have hp : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hφ : HasDerivAt (fun u : ℝ=>u/(v:ℝ)) ((v:ℝ)⁻¹) x := by
    simpa using (hasDerivAt_id x).div_const (v:ℝ)
  have hR := ((lap_deriv (v:=v) hW c a ha hWc t).2.div
    (lap_deriv (v:=v) hw c a ha hc t).2 hB.ne').comp x hφ
  have hfun : tiltedStat v w f = (lap v W / lap v w) ∘ (fun y=>y/(v:ℝ)) := by
    funext y
    exact tilted_to_lap hv w f y
  have hcoef : tiltedCovMean v w f x / (v:ℝ) =
      (lap v (fun y=>y*W y) t * lap v w t - lap v W t *
        lap v (fun y=>y*w y) t) / (lap v w t)^2 * (v:ℝ)⁻¹ := by
    simp only [tiltedCovMean,tilted_to_lap hv,id_eq]
    change (lap v (fun y=>w y*(y*f y)) t / lap v w t -
      lap v (fun y=>w y*y) t / lap v w t * (lap v W t / lap v w t)) / (v:ℝ) =
        (lap v (fun y=>y*W y) t * lap v w t - lap v W t *
          lap v (fun y=>y*w y) t) / (lap v w t)^2 * (v:ℝ)⁻¹
    have h1 : (fun y=>w y*(y*f y)) = (fun y=>y*W y) := by
      funext y
      unfold W
      ring
    have h2 : (fun y=>w y*y) = (fun y=>y*w y) := by
      funext y
      ring
    rw [h1,h2]
    field_simp [hB.ne',hp]
  rw [hfun,hcoef]
  exact hR

theorem tilted_covariance_score {v : ℝ≥0} (hv : v ≠ 0) {w f : ℝ→ℝ}
    (hw : Measurable w) (hf : Measurable f) (hpos : ∀ y, 0 < w y)
    (c a : ℝ) (ha : 0 ≤ a) (hc : ∀ y, |w y|≤Real.exp (c+a * |y|))
    (hfc : ∀ y, |f y| ≤ 1) (x : ℝ) :
    tiltedCovMean v w f x=(v:ℝ)*deriv (tiltedStat v w f) x := by
  rw [(tilted_mean_deriv hv hw hf hpos c a ha hc hfc x).deriv]
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.tilted_mean_deriv
#print axioms SK.ScalarCascade.tilted_covariance_score
