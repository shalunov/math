module
public import SKTJetAverage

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


def logTilt (μ : Measure P) (d : ℝ) (f : P → ℝ) :=
  μ.withDensity (fun z => ENNReal.ofReal (Real.exp (d*(f z-logDraw μ d f))))

theorem log_draw_mgf (a : lightLog μ f) (d : ℝ) :
    (∫ z, Real.exp (d*f z) ∂μ) = Real.exp (d*logDraw μ d f) := by
  by_cases h : d=0
  · simp [h]
  rw [logDraw,if_neg h,mul_div_cancel₀ _ h,Real.exp_log (integral_exp_pos (a.2 _))]

theorem tilt_normal (a : lightLog μ f) (d : ℝ) :
    IsProbabilityMeasure (logTilt μ d f) := by
  constructor
  rw [logTilt,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simp_rw [mul_sub,Real.exp_sub]
  rw [← ofReal_integral_eq_lintegral_ofReal ((a.2 d).div_const _)
    (Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_div,log_draw_mgf a,div_self (Real.exp_pos _).ne',ENNReal.ofReal_one]

theorem tilt_zero (μ : Measure P) (f : P → ℝ) : logTilt μ 0 f = μ := by
  simp [logTilt]

theorem tilt_difference (a : lightLog μ f) (b : lightLog μ g) (d : ℝ) :
    logDraw μ d f - logDraw μ d g =
      logDraw (logTilt μ d g) d (fun y => f y - g y) := by
  by_cases h : d=0
  · subst d
    simp only [tilt_zero,logDraw,if_true,integral_sub (light_int a) (light_int b)]
  conv_rhs => rw [logDraw,if_neg h,logTilt,
    integral_withDensity_eq_integral_toReal_smul
      (f:=fun z => ENNReal.ofReal (Real.exp (d*(g z-logDraw μ d g))))
      (measurable_const.mul (b.1.sub measurable_const)).exp.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,← Real.exp_add]
  have j (x : P) : d*(g x-logDraw μ d g)+d*(f x-g x)=d*f x-d*logDraw μ d g := by ring
  simp_rw [j,Real.exp_sub]
  rw [integral_div,log_draw_mgf a,← Real.exp_sub,Real.log_exp,← mul_sub,mul_div_cancel_left₀ _ h]

theorem draw_heat (h : Measurable F) (d s x : ℝ) :
    logDraw (gaussianReal 0 1) d (fun y => F (x+s*y)) = massStep d s F x := by
  rw [← gaussian_branch h]
  rfl

theorem tame_light (μ : Measure P) [IsProbabilityMeasure μ] (h : Tame f) :
    lightLog μ f := by
  obtain ⟨a,B,h⟩ := h
  exact light_dom (B:=B) (light_const μ 0) a (by simpa using h)

-- REPORTS
end SK
end
end
#check SK.log_draw_mgf
#print axioms SK.log_draw_mgf
#check SK.tilt_normal
#print axioms SK.tilt_normal
#check SK.tilt_zero
#print axioms SK.tilt_zero
#check SK.tilt_difference
#print axioms SK.tilt_difference
#check SK.draw_heat
#print axioms SK.draw_heat
#check SK.tame_light
#print axioms SK.tame_light
