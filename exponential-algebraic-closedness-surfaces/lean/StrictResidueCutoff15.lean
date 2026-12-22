module
public import StrictCornerResidue15
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Real
namespace EAC.ResultI.StrictCone

/-- The support of a one-variable annular cutoff derivative. -/
def cutoffRing (e : ℝ) : Set ℂ := {z | e ≤ ‖z‖ ∧ ‖z‖ ≤ 2*e}

theorem cutoffRing_closed (e : ℝ) : IsClosed (cutoffRing e) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem cutoffRing_le_ball (e : ℝ) : cutoffRing e ⊆ closedBall (0:ℂ) (2*e) := by
  intro z hz; simpa [mem_closedBall,dist_zero_right] using hz.2

theorem cutoffRing_measure (μ : Measure ℂ) [μ.IsAddHaarMeasure] (e : ℝ) (he : 0 ≤ e) :
    μ.real (cutoffRing e) ≤ (2*e)^2 * μ.real (closedBall (0:ℂ) 1) := by
  have u := measureReal_mono (μ:=μ) (cutoffRing_le_ball e) (isCompact_closedBall ..).measure_lt_top.ne
  rwa [Measure.addHaar_real_closedBall' μ (0:ℂ) (by positivity),Complex.finrank_real_complex] at u

/-- A cutoff annulus costs one inverse normal radius. The surviving
logarithmic primitive costs one logarithm. Both are integrated with
respect to the true two-dimensional complex area measure. -/
theorem integrate_cutoff_ring {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] (e C : ℝ) (he : 0 < e) (small : 2*e ≤ 1) (nn : 0 ≤ C)
    (f : ℂ → E) (bound : ∀ z ∈ cutoffRing e, ‖f z‖ ≤ C * (1 + |Real.log ‖z‖|) / e) :
    ‖∫ z in cutoffRing e, f z ∂μ‖ ≤
      (4 * μ.real (closedBall (0:ℂ) 1) * C) * (e*(1+|Real.log e|)) := by
  have finite : μ (cutoffRing e) < ⊤ :=
    lt_of_le_of_lt (measure_mono (cutoffRing_le_ball e)) (isCompact_closedBall ..).measure_lt_top
  have point (z : ℂ) (hz : z ∈ cutoffRing e) : ‖f z‖ ≤ C * (1+|Real.log e|) / e := by
    have pos := he.trans_le hz.1
    have le := Real.log_le_log he hz.1
    have zn := Real.log_nonpos pos.le (hz.2.trans small)
    have en := Real.log_nonpos he.le (hz.1.trans (hz.2.trans small))
    exact (bound z hz).trans (by rw [abs_of_nonpos zn,abs_of_nonpos en]; gcongr)
  have est := norm_setIntegral_le_of_norm_le_const finite point
  refine est.trans ?_
  calc
    C * (1+|Real.log e|) / e * μ.real (cutoffRing e) ≤
        C * (1+|Real.log e|) / e * ((2*e)^2 * μ.real (closedBall (0:ℂ) 1)) :=
      mul_le_mul_of_nonneg_left (cutoffRing_measure μ e he.le) (by positivity)
    _ = _ := by field_simp; ring

theorem cutoff_error_rate : Tendsto (fun e : ℝ => e*(1+|Real.log e|)) (𝓝[>] 0) (𝓝 0) := by
  have hel : Tendsto (fun e : ℝ => Real.log e * e) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) (by norm_num)
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := hid.sub hel
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with e ep el
  rw [abs_of_nonpos (Real.log_nonpos (le_of_lt ep) (le_of_lt el))]
  ring

end EAC.ResultI.StrictCone
end
