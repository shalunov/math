module
public import SKScalarTerminalHeat
public import SKTiltedGaussSlope

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace SK.ScalarCascade

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M A : Ω→ℝ} {B : ℝ}

def terminalMoment (μ : Measure Ω) (M A : Ω→ℝ) (s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ p, Real.exp (x*M p+A p-s*(M p)^2/2)*(M p)^k ∂μ

omit [IsProbabilityMeasure μ] in
theorem terminalMoment_zero (s x : ℝ) :
    terminalMoment μ M A s 0 x = terminalMass μ M A s x := by
  simp [terminalMoment,terminalMass]

def terminalMean (μ : Measure Ω) (M A : Ω→ℝ) (s x : ℝ) : ℝ :=
  terminalMoment μ M A s 1 x / terminalMass μ M A s x

omit [MeasurableSpace Ω] in
theorem terminal_powers_cap (h : ∀ p, |M p|≤1) (p : Ω) (k : ℕ) :
    |(M p)^k| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (h p)

theorem terminal_moment_int (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) (k : ℕ) :
    Integrable (fun p=>Real.exp (x*M p+A p-s*(M p)^2/2)*(M p)^k) μ := by
  apply (terminal_param_integrable hM hA hcap hB s x).mul_bdd (c:=1)
    (hM.pow_const k).aestronglyMeasurable
  exact Eventually.of_forall (fun p=>by
    simpa only [Real.norm_eq_abs] using terminal_powers_cap hcap p k)

omit [MeasurableSpace Ω] in
private theorem terminal_exponent_cap (hcap : ∀ p, |M p|≤1)
    (hB : ∀ p, |A p|≤B) (s x : ℝ) (p : Ω) :
    x*M p+A p-s*(M p)^2/2 ≤ |x|+B+|s| /2 := by
  have h1 := ((le_abs_self (x*M p)).trans_eq (abs_mul x (M p))).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hcap p))
  have h2 := (le_abs_self (A p)).trans (hB p)
  have h3a := pow_le_pow_left₀ (abs_nonneg _) (hcap p) 2
  rw [sq_abs,one_pow] at h3a
  have h3 := mul_le_of_le_one_right (abs_nonneg s) h3a
  have h4 : -(s*(M p)^2) ≤ |s| *(M p)^2 := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs s) (sq_nonneg _)
  linarith

theorem terminal_moment_deriv (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) (k : ℕ) :
    HasDerivAt (terminalMoment μ M A s k) (terminalMoment μ M A s (k+1) x) x := by
  let F := fun (u:ℝ) p=>Real.exp (u*M p+A p-s*(M p)^2/2)*(M p)^k
  let G := fun (u:ℝ) p=>Real.exp (u*M p+A p-s*(M p)^2/2)*(M p)^(k+1)
  let C := Real.exp (|x|+1+B+|s| /2)
  have hf (u : ℝ) : Measurable (F u) := by unfold F; fun_prop
  have hg (u : ℝ) : Measurable (G u) := by unfold G; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun u=>(hf u).aestronglyMeasurable)
    (terminal_moment_int hM hA hcap hB s x k) (hg x).aestronglyMeasurable
    (Eventually.of_forall fun p u hu=>?_ ) (integrable_const C)
    (Eventually.of_forall fun p u _=>?_ )).2
  · have hx : |u-x|<1 := by simpa [Real.dist_eq] using hu
    have hAbs : |u| ≤ |x|+1 := by
      have h := abs_add_le (u-x) x
      rw [sub_add_cancel] at h
      linarith
    change ‖Real.exp (u*M p+A p-s*(M p)^2/2)*(M p)^(k+1)‖ ≤ C
    rw [Real.norm_eq_abs,abs_mul,Real.abs_exp]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (terminal_powers_cap hcap p (k+1))).trans
    apply Real.exp_le_exp.mpr
    exact (terminal_exponent_cap hcap hB s u p).trans (by linarith)
  · have h0 := ((hasDerivAt_id u).mul_const (M p)).add_const (A p-s*(M p)^2/2)
    have h1 := h0.exp.mul_const ((M p)^k)
    change HasDerivAt
      (fun y : ℝ=>Real.exp (y*M p+A p-s*(M p)^2/2)*(M p)^k)
      (Real.exp (u*M p+A p-s*(M p)^2/2)*(M p)^(k+1)) u
    simpa only [id_eq,one_mul,sub_eq_add_neg,add_assoc,pow_succ',mul_assoc] using h1

theorem terminal_value_deriv (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) :
    HasDerivAt (terminalValue μ M A s) (terminalMean μ M A s x) x := by
  have h0 := terminal_moment_deriv (μ:=μ) hM hA hcap hB s x 0
  rw [show terminalMoment μ M A s 0 = terminalMass μ M A s from
    funext (fun y=>terminalMoment_zero s y)] at h0
  exact (h0.log (terminal_positive hM hA hcap hB s x).ne')

theorem terminal_mean_cap (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) :
    |terminalMean μ M A s x| ≤ 1 := by
  have hz := terminal_positive (μ:=μ) hM hA hcap hB s x
  rw [terminalMean,abs_div,abs_of_pos hz,div_le_iff₀ hz,one_mul,terminalMoment,terminalMass]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (terminal_moment_int hM hA hcap hB s x 1).abs
    (terminal_param_integrable hM hA hcap hB s x)
  intro p
  change |Real.exp (x*M p+A p-s*(M p)^2/2)*(M p)^1| ≤
    Real.exp (x*M p+A p-s*(M p)^2/2)
  rw [abs_mul,Real.abs_exp,pow_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hcap p)

theorem terminal_mean_deriv (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) :
    HasDerivAt (terminalMean μ M A s)
      (terminalMoment μ M A s 2 x / terminalMass μ M A s x -
        (terminalMean μ M A s x)^2) x := by
  have h0 := terminal_moment_deriv (μ:=μ) hM hA hcap hB s x 0
  rw [show terminalMoment μ M A s 0 = terminalMass μ M A s from
    funext (fun y=>terminalMoment_zero s y)] at h0
  have h1 := terminal_moment_deriv (μ:=μ) hM hA hcap hB s x 1
  have hz := terminal_positive (μ:=μ) hM hA hcap hB s x
  have h := h1.div h0 hz.ne'
  have eq : (terminalMoment μ M A s 2 x * terminalMass μ M A s x -
        terminalMoment μ M A s 1 x * terminalMoment μ M A s 1 x) /
        terminalMass μ M A s x ^ 2 =
      terminalMoment μ M A s 2 x / terminalMass μ M A s x -
        (terminalMean μ M A s x)^2 := by
    unfold terminalMean
    field_simp [hz.ne']
  rw [eq] at h
  exact h

theorem terminal_value_upper (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s x : ℝ) :
    terminalValue μ M A s x ≤ B+|s| /2+|x| := by
  have hz := terminal_positive (μ:=μ) hM hA hcap hB s x
  have h : terminalMass μ M A s x ≤ Real.exp (B+|s| /2+|x|) := by
    unfold terminalMass
    refine (integral_mono (terminal_param_integrable hM hA hcap hB s x)
      (integrable_const (Real.exp (B+|s| /2+|x|))) (fun p=>?_)).trans_eq (by simp)
    apply Real.exp_le_exp.mpr
    exact (terminal_exponent_cap hcap hB s x p).trans_eq (by ring)
  simpa only [terminalValue,Real.log_exp] using Real.log_le_log hz h

/-- Last-gap Gaussian identity instantiated at the literal free
    terminal mass and its normalized magnetization. No derivative of
    a proxy response is inserted. -/
theorem terminal_covariance_score (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p, |M p|≤1) (hB : ∀ p, |A p|≤B) (s : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0≤a) (x : ℝ) :
    let w := fun y=>Real.exp (a*terminalValue μ M A s y)
    let f := terminalMean μ M A s
    tiltedCovMean v w f x = (v:ℝ)*deriv (tiltedStat v w f) x := by
  intro w f
  have hm : Continuous (terminalMean μ M A s) := continuous_iff_continuousAt.mpr
    fun y=>(terminal_mean_deriv hM hA hcap hB s y).continuousAt
  have hvv : Continuous (terminalValue μ M A s) := continuous_iff_continuousAt.mpr
    fun y=>(terminal_value_deriv hM hA hcap hB s y).continuousAt
  have hw : Measurable w := (measurable_const.mul hvv.measurable).exp
  refine tilted_covariance_score hv hw hm.measurable (fun y=>Real.exp_pos _)
    (a*(B+|s| /2)) a ha (fun y=>?_ ) (terminal_mean_cap hM hA hcap hB s) x
  change |Real.exp (a*terminalValue μ M A s y)| ≤
    Real.exp (a*(B+|s| /2)+a* |y|)
  rw [Real.abs_exp,Real.exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (terminal_value_upper hM hA hcap hB s y) ha

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.terminal_value_deriv
#print axioms SK.ScalarCascade.terminal_mean_deriv
#print axioms SK.ScalarCascade.terminal_covariance_score
