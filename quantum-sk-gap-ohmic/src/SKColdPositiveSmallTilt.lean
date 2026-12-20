module
public import SKColdPicardCap

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace SKCold

/-- The bounded-exponential error estimate for a true normalized
positive tilt. The constants use |observable|≤1 and |action|≤18. -/
theorem normalized_positive_small_tilt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {A X : α→ℝ}
    (hA : Measurable A) (hX : Measurable X) (hAB : ∀ y,|A y|≤18)
    (hXB : ∀ y,|X y|≤1) {c : ℝ} (hc : 0<c) (hcone : c≤1)
    (hCov : c≤∫ y,A y*(X y-(∫ z,X z ∂μ)) ∂μ) :
    let lam := c/1296
    (∫ y,X y ∂μ)+c^2/(2592*Real.exp 1)≤
      (∫ y,Real.exp (lam*A y)*X y ∂μ)/(∫ y,Real.exp (lam*A y) ∂μ) := by
  intro lam
  let m := ∫ y,X y ∂μ
  let Y := fun y=>X y-m
  let W := fun y=>Real.exp (lam*A y)
  let R := fun y=>W y-1-lam*A y
  let Cov := ∫ y,A y*Y y ∂μ
  have hLam₀ : 0<lam := div_pos hc (by norm_num)
  have hLam₁ : lam≤1/18 := by dsimp [lam]; linarith
  have ih {f : α→ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ y,|f y|≤B) :
      Integrable f μ := (integrable_const B).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs]; exact hb y)
  have hXm : |m|≤1 := by
    rw [←Real.norm_eq_abs]
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (f:=X)
      (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs]; exact hXB y))
  have hYm : Measurable Y := hX.sub_const m
  have hYB (y : α) : |Y y|≤2 :=
    (abs_sub _ _).trans (by linarith [hXB y,hXm])
  have hWM : Measurable W := Real.measurable_exp.comp (hA.const_mul lam)
  have hLamA (y : α) : |lam*A y|≤1 := by
    rw [abs_mul,abs_of_pos hLam₀]
    calc
      _ ≤ lam*18 := mul_le_mul_of_nonneg_left (hAB y) hLam₀.le
      _ ≤ _ := by linarith
  have hWB (y : α) : |W y|≤Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos (lam*A y))]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hLamA y))
  have hiW := ih hWM hWB
  have hiX := ih hX hXB
  have hiY := ih hYm hYB
  have hiv (y : α) : |A y*Y y|≤36 := by
    rw [abs_mul]
    exact (mul_le_mul (hAB y) (hYB y) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hiV : Integrable (fun y=>A y*Y y) μ := ih (hA.mul hYm) hiv
  have hRmeas : Measurable R := (hWM.sub_const 1).sub (hA.const_mul lam)
  have hRB (y : α) : |R y|≤324*lam^2 := by
    have hb : lam * |A y| ≤ lam*18 := mul_le_mul_of_nonneg_left (hAB y) hLam₀.le
    have hq := pow_le_pow_left₀ (mul_nonneg hLam₀.le (abs_nonneg (A y))) hb 2
    refine (Real.abs_exp_sub_one_sub_id_le (hLamA y)).trans ?_
    rw [←sq_abs (lam*A y),abs_mul,abs_of_pos hLam₀]
    nlinarith
  have hError (y : α) : |R y*Y y|≤648*lam^2 := by
    rw [abs_mul]
    exact (mul_le_mul (hRB y) (hYB y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hiErr : Integrable (fun y=>R y*Y y) μ := ih (hRmeas.mul hYm) hError
  have hiWX : Integrable (fun y=>W y*X y) μ := by
    apply ih (f:=fun y=>W y*X y) (B:=Real.exp 1*1) (hWM.mul hX)
    intro y
    rw [abs_mul]
    exact mul_le_mul (hWB y) (hXB y) (abs_nonneg _) (Real.exp_pos _).le
  have hiA : Integrable (fun y=>lam*(A y*Y y)) μ := hiV.const_mul lam
  have hiYA : Integrable (fun y=>Y y+lam*(A y*Y y)) μ := hiY.add hiA
  have hZ : 0<∫ y,W y ∂μ := by
    refine (Real.exp_pos (-1)).trans_le ?_
    have h := integral_mono (μ:=μ) (integrable_const (Real.exp (-1))) hiW (fun y=>
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hLamA y)))
    simpa using h
  have hZB : (∫ y,W y ∂μ)≤Real.exp 1 := by
    simpa using (integral_mono (μ:=μ) hiW (integrable_const (Real.exp 1))
      (fun y=>(le_abs_self _).trans (hWB y)))
  have hYzero : (∫ y,Y y ∂μ)=0 := by
    rw [show Y=fun y=>X y-m from rfl,integral_sub hiX (integrable_const m)]
    simp [m]
  have hErrLo : -(648*lam^2)≤∫ y,R y*Y y ∂μ := by
    simpa using (integral_mono (μ:=μ) (integrable_const (-(648*lam^2))) hiErr
      (fun y=>neg_le_of_abs_le (hError y)))
  have hNum : (∫ y,W y*X y ∂μ)-m*(∫ y,W y ∂μ)=lam*Cov+(∫ y,R y*Y y ∂μ) := by
    calc
      _ = ∫ y,W y*Y y ∂μ := by
        have e (y : α) : W y*Y y=W y*X y-m*W y := by unfold Y; ring
        simp_rw [e]
        rw [integral_sub hiWX (hiW.const_mul m),integral_const_mul]
      _ = ∫ y,(Y y+lam*(A y*Y y))+R y*Y y ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y=>by unfold R; ring)
      _ = _ := by
        rw [integral_add hiYA hiErr,integral_add hiY hiA,hYzero,zero_add,integral_const_mul]
  have hGain : c^2/2592≤lam*Cov+(∫ y,R y*Y y ∂μ) := by
    have h : c≤Cov := hCov
    calc
      _ = lam*c + -(648*lam^2) := by dsimp [lam]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h hLam₀.le) hErrLo
  change m+c^2/(2592*Real.exp 1)≤(∫ y,W y*X y ∂μ)/(∫ y,W y ∂μ)
  apply (le_div_iff₀ hZ).mpr
  rw [add_mul]
  have hzEq : c^2/(2592*Real.exp 1)*Real.exp 1=c^2/2592 := by
    field_simp [(Real.exp_pos (1:ℝ)).ne']
  have hzFloor : c^2/(2592*Real.exp 1)*(∫ y,W y ∂μ)≤c^2/2592 :=
    (mul_le_mul_of_nonneg_left hZB (by positivity)).trans_eq hzEq
  linarith

end SKCold
end
#print axioms SKCold.normalized_positive_small_tilt
