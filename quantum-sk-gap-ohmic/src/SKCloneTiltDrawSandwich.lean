module
public import SKTHeatLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
  {F G : P→ℝ}

/-- The Pass11 Gaussian log tilt and the actual interpreted
probability's ordinary density ratio are the same measure. -/
theorem clone_logTilt_exact_actual (h : lightLog μ F) (m : ℝ) :
    logTilt μ m F = μ.tilted (fun z=>m*F z) := by
  unfold logTilt Measure.tilted
  congr 1
  funext z
  rw [log_draw_mgf h m,← Real.exp_sub]
  congr 2
  ring

/-- A normalized original-vector child admits the exact two-sided
Jensen bound with its untested tilted law. No scalar-coordinate
decomposition is required, and zero mass is included. -/
theorem clone_actual_log_draw_sandwich (hF : lightLog μ F) (hG : lightLog μ G)
    (hΔ : Tame (fun z=>G z-F z)) {m : ℝ} (hm : m∈Set.Icc (0:ℝ) 1) :
    (∫ z,G z-F z ∂μ.tilted (fun z=>m*F z)) ≤ logDraw μ m G-logDraw μ m F ∧
      Real.exp (logDraw μ m G - logDraw μ m F) ≤
        ∫ z,Real.exp (G z-F z) ∂μ.tilted (fun z=>m*F z) := by
  rw [← clone_logTilt_exact_actual hF m,tilt_difference hG hF]
  have := tilt_normal hF m
  exact log_draw_pair (tame_light _ hΔ) hm

end SK
end
end
#print axioms SK.clone_actual_log_draw_sandwich
