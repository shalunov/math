module
public import SKTForwardTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem field_oscillation (h : heatSmooth F) (x y : ℝ) :
    |deriv F (x+y)-deriv F x| ≤ 3 * |y| := by
  by_cases p : |y| ≤ 1
  · by_cases a : y = 0
    · simp [a]
    have v := jet_second_bounds h x p
    apply le_of_mul_le_mul_right _ (abs_pos.mpr a)
    rw [← abs_mul,abs_of_nonneg v.1,mul_assoc,←sq,sq_abs,mul_comm (3:ℝ)]
    exact v.2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  exact (abs_sub _ _).trans (by linarith [(h (x+y)).1,(h x).1])

theorem shift_tilt (a : lightLog μ f) (d c : ℝ) :
    logTilt μ d (fun y => f y + c) = logTilt μ d f := by
  simp only [logTilt,shift_draw a,add_sub_add_right_eq_sub]

theorem tilt_var_dom (a : lightLog μ f) (b : lightLog μ g)
    (e : ∀ x, |f x| ≤ g x) (v : |d| ≤ 1)
    {H : P → ℝ} (h : ∀ x, 0 ≤ H x) (l : ∀ x, H x ≤ 9*g x^2) :
    (∫ x, H x ∂logTilt μ d f) ≤ 9*cgfBudget μ g := by
  rw [logTilt,integral_withDensity_eq_integral_toReal_smul
    (f:=fun z => ENNReal.ofReal (Real.exp (d*(f z-logDraw μ d f))))
    (measurable_const.mul (a.1.sub measurable_const)).exp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [mul_sub,
    Real.exp_sub,div_mul_eq_mul_div,integral_div,← log_draw_mgf a]
  rw [cgfBudget,← mul_div_assoc,← integral_const_mul]
  apply div_le_div₀ _ _ (integral_exp_pos (b.2 (-1)))
    (integral_mono (b.2 (-1)) (a.2 d) (fun x => (exp_under e v x).1))
  · exact integral_nonneg (fun x => by positivity)
  apply integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (Real.exp_pos _).le (h x))
    ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet (light_interior b 1) 2).const_mul _)
  filter_upwards with x
  change _ ≤ 9 * (g x ^ 2 * Real.exp (1*g x))
  rw [← mul_assoc,mul_comm _ (Real.exp _)]
  exact mul_le_mul (exp_under e v x).2 (l x) (h x) (Real.exp_pos _).le

-- REPORTS
end SK
end
end
#check SK.field_oscillation
#print axioms SK.field_oscillation
#check SK.shift_tilt
#print axioms SK.shift_tilt
#check SK.tilt_var_dom
#print axioms SK.tilt_var_dom
