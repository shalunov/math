module
public import WeightedJensenSlope16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

theorem avg_growth (hr:0<r)(le:r≤R)(an:AnalyticOnNhd ℂ f (closedBall c R)):
    circleAverage (log ‖f ·‖) c R-circleAverage (log ‖f ·‖) c r ≤
    (count f c R:ℝ)*(log R-log r):=by
  rw [jensen_bank (hr.trans_le le) le_rfl an,jensen_bank hr le an,add_sub_add_right_eq_sub]
  rw [←Finset.sum_sub_distrib]
  simp only [count,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _=>by
    rw [←mul_sub];apply mul_le_mul_of_nonneg_left (kernel_slope hr le i)
    exact_mod_cast an.divisor_nonneg i)

theorem count_finsum:count f c R=∑ᶠ u,divisor f (closedBall c R) u:=by
  symm;apply finsum_eq_sum_of_support_subset;intro u hu;simpa [bank] using hu

theorem two_circle_charge (hr:0<r)(le:r<R)(an:AnalyticOnNhd ℂ f (closedBall c R))(k:ℕ)
    (A U:ℝ)(lower:∀z∈sphere c R,A≤log ‖f z‖)(upper:∀z∈sphere c r,log ‖f z‖≤U)
    (sep:((k:ℝ)-1)*(log R-log r)<A-U):
    (k:ℤ)≤∑ᶠ u,divisor f (closedBall c R) u:=by
  have mass:=avg_growth hr le.le an
  have out: A≤circleAverage (log ‖f ·‖) c R:=by
    rw [←circleAverage_const A c R]
    exact circleAverage_mono (by exact intervalIntegrable_const)
      ((an.mono (show sphere c |R|⊆closedBall c R by rw [abs_of_pos (hr.trans le)];exact sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm)
      (by simpa only [abs_of_pos (hr.trans le)] using lower)
  have inn:circleAverage (log ‖f ·‖) c r≤U:=by
    apply circleAverage_mono_on_of_le_circle
    · exact ((an.mono (show sphere c |r|⊆closedBall c R by rw [abs_of_pos hr];exact sphere_subset_closedBall.trans (closedBall_subset_closedBall le.le))).meromorphicOn.circleIntegrable_log_norm)
    · simpa only [abs_of_pos hr] using upper
  rw [←count_finsum];by_contra! bad
  have h:(count f c R:ℤ)≤(k:ℤ)-1:=by omega
  have h':(count f c R:ℝ)≤(k:ℝ)-1:=by exact_mod_cast h
  have h'' :=mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr (Real.log_le_log hr le.le))
  linarith
end EACJensen16
end
