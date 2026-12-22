module
public import WeightedJensenCount16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

theorem monomial_charge (hr:0<r)(sep:3*r<R)(an:AnalyticOnNhd ℂ f (closedBall c R))
    (a:ℂ)(ne:a≠0)(k:ℕ)
    (ou:∀z∈sphere c R,‖f z-a*(z-c)^k‖≤‖a*(z-c)^k‖/2)
    (inn:∀z∈sphere c r,‖f z-a*(z-c)^k‖≤‖a*(z-c)^k‖/2):
    (k:ℤ)≤∑ᶠ u,divisor f (closedBall c R) u:=by
  have lr:r<R:=by linarith
  have hR:=hr.trans lr
  have na:0<‖a‖:=norm_pos_iff.mpr ne
  have ln (t:ℝ)(ht:0<t):0<‖a‖*t^k:=mul_pos na (pow_pos ht _)
  apply two_circle_charge hr lr an k (log (‖a‖*R^k/2)) (log (3*(‖a‖*r^k)/2))
  · intro z hz;have m:=ou z hz
    have eq:‖a*(z-c)^k‖=‖a‖*R^k:=by rw [norm_mul,norm_pow,mem_sphere_iff_norm.mp hz]
    apply Real.log_le_log (by positivity)
    have h:=norm_sub_norm_le (a*(z-c)^k) (f z)
    rw [norm_sub_rev,eq] at h;rw [eq] at m;linarith
  · intro z hz;have m:=inn z hz
    have eq:‖a*(z-c)^k‖=‖a‖*r^k:=by rw [norm_mul,norm_pow,mem_sphere_iff_norm.mp hz]
    have low:=norm_sub_norm_le (a*(z-c)^k) (f z)
    have hi:=norm_sub_norm_le (f z) (a*(z-c)^k)
    rw [norm_sub_rev] at low;rw [eq] at hi low m
    apply Real.log_le_log (by linarith [ln r hr]);linarith
  · have pos3:0<(3:ℝ):=by norm_num
    have g:log 3+log r<log R:=by rw [←Real.log_mul pos3.ne' hr.ne'];exact Real.log_lt_log (by positivity) sep
    rw [Real.log_div (ln R hR).ne' (by norm_num),Real.log_div (mul_pos pos3 (ln r hr)).ne' (by norm_num),
      Real.log_mul pos3.ne' (ln r hr).ne',Real.log_mul na.ne' (pow_pos hR k).ne',Real.log_mul na.ne' (pow_pos hr k).ne',Real.log_pow,Real.log_pow]
    nlinarith
end EACJensen16
end
