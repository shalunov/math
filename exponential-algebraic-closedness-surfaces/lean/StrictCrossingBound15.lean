module
public import StrictResidueCutoff15
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Real
namespace EAC.ResultI.StrictCone

/-- Integrable majorant which overestimates both a simple logarithmic pole
and a possible log primitive in the same transverse variable. -/
def simpleLogPole (z : ℂ) : ℝ := (1+|Real.log ‖z‖|)/‖z‖

theorem simpleLogPole_nonneg (z : ℂ) : 0 ≤ simpleLogPole z := by unfold simpleLogPole; positivity

theorem simpleLogPole_integrable (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    IntegrableOn simpleLogPole (ball 0 1) μ := by
  apply integrableOn_ball_of_norm_le_rpow (C:=3) (α:=3/2)
    (by simp) (by rw [Complex.finrank_real_complex]; norm_num)
  · apply (ae_restrict_iff' measurableSet_ball).mpr
    apply Eventually.of_forall
    intro z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (simpleLogPole_nonneg _)]
    by_cases zz : z = 0
    · subst z; norm_num [simpleLogPole]
    let r := ‖z‖
    have pos : 0 < r := norm_pos_iff.mpr zz
    have r1 : r ≤ 1 := (show r < 1 from by simpa [r,mem_ball,dist_zero_right] using hz).le
    have log := Real.abs_log_mul_self_rpow_lt r (1/2) pos r1 (by norm_num)
    have weak : r^(1/2:ℝ) ≤ 1 := Real.rpow_le_one pos.le r1 (by norm_num)
    have powpos := Real.rpow_pos_of_pos pos (3/2)
    have half := Real.rpow_pos_of_pos pos (1/2)
    rw [abs_mul,abs_of_pos half] at log
    have sum : (1+|Real.log r|)*r^(1/2:ℝ) ≤ 3 := by nlinarith
    have pow : r^(3/2:ℝ) = r^(1/2:ℝ)*r := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add pos,Real.rpow_one]
    change (1+|Real.log r|)/r ≤ 3*r^(-(3/2:ℝ))
    rw [Real.rpow_neg pos.le,← div_eq_mul_inv,div_le_div_iff₀ pos powpos,pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right sum pos.le
  · unfold simpleLogPole
    exact ((measurable_const.add (continuous_abs.measurable.comp (Real.measurable_log.comp measurable_norm))).div measurable_norm).aestronglyMeasurable

def tangentialMeasure (d : ℕ) : Measure (Vec d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure ℂ).restrict (ball 0 1))

def crossingMajorant (z : Vec d) : ℝ := ∏ i, simpleLogPole (z i)

theorem crossingMajorant_integrable (d : ℕ) : Integrable (@crossingMajorant d) (tangentialMeasure d) := by
  exact Integrable.fintype_prod (fun _ => simpleLogPole_integrable volume)

/-- A full crossing-chart boundary term, integrated in genuine complex
product measure. No bound on the other simple poles away from their own
divisors is required. -/
theorem integrate_crossing_cutoff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e C : ℝ) (he : 0 < e) (small : 2*e ≤ 1) (nn : 0 ≤ C) (f : Vec d → ℂ → E)
    (bound : ∀ y z, z ∈ cutoffRing e → ‖f y z‖ ≤
      (C*crossingMajorant y) * (1+|Real.log ‖z‖|)/e) :
    ‖∫ y, (∫ z in cutoffRing e, f y z) ∂(tangentialMeasure d)‖ ≤
      (4 * volume.real (closedBall (0:ℂ) 1) * C) *
      (e*(1+|Real.log e|)) * ∫ y, crossingMajorant y ∂(tangentialMeasure d) := by
  let a := (4 * volume.real (closedBall (0:ℂ) 1) * C) * (e*(1+|Real.log e|))
  have point (y : Vec d) : ‖∫ z in cutoffRing e, f y z‖ ≤ a * crossingMajorant y := by
    have ny : 0 ≤ crossingMajorant y := Finset.prod_nonneg (fun j _ => simpleLogPole_nonneg _)
    have h := integrate_cutoff_ring volume e (C*crossingMajorant y) he small (mul_nonneg nn ny) (f y) (bound y)
    exact h.trans_eq (by dsimp [a]; ring)
  have h := norm_integral_le_of_norm_le ((crossingMajorant_integrable d).const_mul a) (.of_forall point)
  rwa [integral_const_mul] at h

end EAC.ResultI.StrictCone
end
