module
public import SKTiltedGaussSlope
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ProbabilityTheory
namespace SK.ScalarCascade

theorem monotone_secant_square {f : ℝ→ℝ} (hm : Monotone f) {U : ℝ}
    (hLip : ∀ x y, |f x-f y|≤U* |x-y|) (x y : ℝ) :
    (f x-f y)^2 ≤ U * ((x-y)*(f x-f y)) := by
  have hh : 0≤(x-y)*(f x-f y) := by
    rcases le_total y x with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm h))
  have h := mul_le_mul_of_nonneg_right (hLip x y) (abs_nonneg (f x-f y))
  rw [← pow_two,sq_abs,mul_assoc,← abs_mul,abs_of_nonneg hh] at h
  exact h

/-- One-pivot proof of the conditional variance comparison. -/
theorem variance_pivot_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ→ℝ}
    (hi : MemLp id 2 μ) (hf : MemLp f 2 μ) (hm : Monotone f) {U : ℝ}
    (hLip : ∀ x y, |f x-f y|≤U* |x-y|) :
    Var[f; μ] ≤ U*cov[id,f; μ] := by
  let a := ∫ y, y ∂μ
  let c := f a
  let X := fun y : ℝ=>y-a
  let F := fun y : ℝ=>f y-c
  have hX : MemLp X 2 μ := hi.sub (memLp_const a)
  have hF : MemLp F 2 μ := hf.sub (memLp_const c)
  have hi1 := hi.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hf1 := hf.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hzero : (∫ y,X y ∂μ)=0 := by
    unfold X
    have hi2 : Integrable (fun y : ℝ=>y) μ := hi1
    rw [integral_sub hi2 (integrable_const a)]
    simp [a]
  have hco := covariance_eq_sub hX hF
  have he : cov[X,F; μ]=cov[id,f; μ] := by
    unfold X F
    exact (covariance_sub_const_left (Y:=fun y=>f y-c) hi1 a).trans
      (covariance_sub_const_right (X:=id) hf1 c)
  rw [he,hzero,zero_mul,sub_zero] at hco
  have hV : Var[f; μ] ≤ ∫ y, (F y)^2 ∂μ := by
    rw [← variance_sub_const hf.aestronglyMeasurable c,variance_eq_sub hF]
    exact sub_le_self _ (sq_nonneg _)
  refine hV.trans ?_
  rw [hco,← integral_const_mul]
  refine integral_mono (memLp_two_iff_integrable_sq hF.aestronglyMeasurable |>.mp hF)
    ((hX.integrable_mul hF).const_mul U) ?_
  intro y
  exact monotone_secant_square hm hLip y a

def terminalHeatLaw (v : ℝ≥0) (g : ℝ→ℝ) (x : ℝ) : Measure ℝ :=
  (gaussianReal x v).tilted g

theorem terminalHeat_integral (v : ℝ≥0) (g f : ℝ→ℝ) (x : ℝ) :
    (∫ y, f y ∂terminalHeatLaw v g x)=tiltedStat v (fun y=>Real.exp (g y)) f x := by
  unfold terminalHeatLaw tiltedStat
  rw [integral_tilted]
  simp_rw [smul_eq_mul,div_mul_eq_mul_div,integral_div]

private theorem heat_weight_int {g : ℝ→ℝ} (hg : Measurable g) (c a : ℝ)
    (ha : 0≤a) (hcap : ∀ y, g y≤c+a* |y|) (v : ℝ≥0) (x : ℝ) :
    Integrable (fun y=>Real.exp (g y)) (gaussianReal x v) :=
  (exp_abs_const_integrable c a ha x v).mono' hg.exp.aestronglyMeasurable
    (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,Real.abs_exp]; exact Real.exp_le_exp.mpr (hcap y))

theorem terminalHeat_probability {g : ℝ→ℝ} (hg : Measurable g) (c a : ℝ)
    (ha : 0≤a) (hcap : ∀ y, g y≤c+a* |y|) (v : ℝ≥0) (x : ℝ) :
    IsProbabilityMeasure (terminalHeatLaw v g x) :=
  isProbabilityMeasure_tilted (heat_weight_int hg c a ha hcap v x)

theorem terminalHeat_coordinate_L2 {g : ℝ→ℝ} (hg : Measurable g) (c a : ℝ)
    (ha : 0≤a) (hcap : ∀ y, g y≤c+a* |y|) (v : ℝ≥0) (x : ℝ) :
    MemLp id 2 (terminalHeatLaw v g x) := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  unfold terminalHeatLaw
  apply (integrable_tilted_iff (heat_weight_int hg c a ha hcap v x) _).mpr
  refine (exp_abs_const_integrable c (a+2) (by positivity) x v).mono'
    (show Measurable (fun y : ℝ=>Real.exp (g y) * (id y)^2) from by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun y=>?_ )
  change ‖Real.exp (g y) * y^2‖≤Real.exp (c+(a+2)* |y|)
  rw [Real.norm_eq_abs,abs_mul,Real.abs_exp,abs_of_nonneg (sq_nonneg y)]
  have h0 : y^2≤Real.exp |y| ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp |y|)) 2
  refine (mul_le_mul (Real.exp_le_exp.mpr (hcap y)) h0 (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  norm_num
  ring

/-- Variance bound at a genuine normalized tilted terminal heat step;
    derivative is of its exact earlier mean, not of an auxiliary model. -/
theorem last_gap_variance_score {g f : ℝ→ℝ} (hg : Measurable g) (hf : Measurable f)
    (hm : Monotone f) (hcapf : ∀ y, |f y|≤1) {U : ℝ}
    (hLip : ∀ y z, |f y-f z|≤U* |y-z|) (c a : ℝ)
    (ha : 0≤a) (hcap : ∀ y, g y≤c+a* |y|) {v : ℝ≥0} (hv : v≠0) (x : ℝ) :
    Var[f; terminalHeatLaw v g x] ≤
      U*(v:ℝ)*deriv (tiltedStat v (fun y=>Real.exp (g y)) f) x := by
  let ν := terminalHeatLaw v g x
  have := terminalHeat_probability hg c a ha hcap v x
  have hi := terminalHeat_coordinate_L2 hg c a ha hcap v x
  have hfL : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using hcapf y)
  have h := variance_pivot_bound hi hfL hm hLip
  rw [covariance_eq_sub hi hfL] at h
  change Var[f; ν] ≤ U * (∫ y, id y*f y ∂ν -
      (∫ y, id y ∂ν) * (∫ y, f y ∂ν)) at h
  simp only [ν,terminalHeat_integral,id_eq] at h
  change Var[f; ν] ≤ U*tiltedCovMean v (fun y=>Real.exp (g y)) f x at h
  rw [tilted_covariance_score hv hg.exp hf (fun _=>Real.exp_pos _) c a ha
    (fun y=>by rw [Real.abs_exp,Real.exp_le_exp]; exact hcap y) hcapf x,← mul_assoc] at h
  exact h

/-- Pure SK last-gap contradiction in exponent-bias coordinates.
    The β² in the Gaussian variance and the two 1/β factors in
    the response slopes cancel exactly. Both contact/martingale
    identities and the strictly physical slope cap are inputs. -/
theorem strict_pure_last_gap {μ : Measure ℝ} [IsProbabilityMeasure μ] {g f : ℝ→ℝ}
    (hg : Measurable g) (hf : Measurable f) (hm : Monotone f)
    (hcapf : ∀ y, |f y|≤1) (c a β r q U : ℝ) (hb : 0<β) (hr : r<q)
    (hU : 0≤U) (hU' : U<1) (ha : 0≤a) (hcap : ∀ y,g y≤c+a* |y|)
    (hLip : ∀ y z, |f y-f z|≤(U/β)* |y-z|)
    (v : ℝ≥0) (hv : (v:ℝ)=β^2*(q-r))
    (hV : Integrable (fun x=>Var[f;terminalHeatLaw v g x]) μ)
    (hu : Integrable (deriv (tiltedStat v (fun y=>Real.exp (g y)) f)) μ)
    (hcontact : (∫ x,Var[f;terminalHeatLaw v g x] ∂μ)=q-r)
    (hstart : (∫ x,deriv (tiltedStat v (fun y=>Real.exp (g y)) f) x ∂μ)≤1/β) :
    False := by
  have hvp : 0<(v:ℝ) := by rw [hv]; positivity
  have hvz : v≠0 := by exact_mod_cast hvp.ne'
  have hvar := integral_mono hV (hu.const_mul ((U/β)*(v:ℝ))) (fun x=>
    last_gap_variance_score hg hf hm hcapf hLip c a ha hcap hvz x)
  rw [hcontact,integral_const_mul] at hvar
  have hbound := hvar.trans (mul_le_mul_of_nonneg_left hstart (by positivity))
  rw [hv] at hbound
  have hNorm : (U/β*(β^2*(q-r)))*(1/β)=U*(q-r) := by
    field_simp [hb.ne']
  rw [hNorm] at hbound
  exact (not_le.mpr (by simpa only [one_mul] using
    mul_lt_mul_of_pos_right hU' (sub_pos.mpr hr))) hbound

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.variance_pivot_bound
#print axioms SK.ScalarCascade.last_gap_variance_score
#print axioms SK.ScalarCascade.strict_pure_last_gap
