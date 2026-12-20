module

public import SKMehlerBridge

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace SK.PhysicalRenewal.Mehl

def thermTrace (Ω β : ℝ) := ∫ x : ℝ, kernel Ω β x x

def loopPairDensity (Ω s t x y : ℝ) :=
  kernel Ω s x y*kernel Ω t y x / thermTrace Ω (s+t)

def loopRatio (Ω s t : ℝ) := (sh Ω s+sh Ω t)/sh Ω (s+t)

theorem rateVariance_coe {a : ℝ} (ha : 0<a) : (rateVariance a : ℝ) = 1/(2*a) :=
  Real.coe_toNNReal _ (by positivity)

theorem rateVariance_ne {a : ℝ} (ha : 0<a) : rateVariance a≠0 := by
  have h : 0 < (rateVariance a : ℝ) := by rw [rateVariance_coe ha]; positivity
  exact_mod_cast h.ne'

theorem kernel_diag_thermal_pdf {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (x : ℝ) :
    kernel Ω β x x / thermTrace Ω β = gaussianPDFReal 0 (rateVariance (diagRate Ω β)) x := by
  have hd := diagRate_pos hΩ hb
  have hn : 0<normalizer Ω β := by
    have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ hb)
    unfold normalizer
    positivity
  have hz : 0<Real.sqrt (Real.pi/diagRate Ω β) := by positivity
  rw [kernel_diagonal, thermTrace, kernel_trace_raw, gaussianPDFReal_rate hd, sub_zero]
  have h : Real.sqrt (diagRate Ω β/Real.pi) = (Real.sqrt (Real.pi/diagRate Ω β))⁻¹ := by
    rw [←Real.sqrt_inv, inv_div]
  rw [h]
  field_simp [hn.ne',hz.ne']

theorem coalMean_diagonal {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) (x : ℝ) :
    coalMean Ω s t x x = loopRatio Ω s t*x := by
  have hS : 0<sh Ω s := Real.sinh_pos_iff.mpr (mul_pos hΩ hs)
  have hT : 0<sh Ω t := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have hu : 0<sh Ω (s+t) := Real.sinh_pos_iff.mpr (mul_pos hΩ (add_pos hs ht))
  unfold coalMean loopRatio
  rw [coalA_formula hΩ hs ht]
  change ((Ω/sh Ω s)*x+(Ω/sh Ω t)*x)/(2*(Ω*sh Ω (s+t)/(2*sh Ω s*sh Ω t))) = _
  field_simp [hΩ.ne',hS.ne',hT.ne',hu.ne']
  ring

/-- The normalized periodic two-time cylinder is the actual pair of
Mehler heat factors divided by the physical diagonal trace. -/
theorem loopPairDensity_gaussian {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t)
    (x y : ℝ) :
    loopPairDensity Ω s t x y =
      gaussianPDFReal 0 (rateVariance (diagRate Ω (s+t))) x *
      gaussianPDFReal (loopRatio Ω s t*x) (rateVariance (coalA Ω s t)) y := by
  rw [loopPairDensity,kernel_pinned_cut hΩ hs ht,coalMean_diagonal hΩ hs ht]
  calc
    _ = (kernel Ω (s+t) x x / thermTrace Ω (s+t)) *
        gaussianPDFReal (loopRatio Ω s t*x) (rateVariance (coalA Ω s t)) y := by ring
    _ = _ := by rw [kernel_diag_thermal_pdf hΩ (add_pos hs ht)]

private theorem pdf_mean (m : ℝ) {v : ℝ≥0} (hv : v≠0) :
    (∫ x : ℝ, gaussianPDFReal m v x*x) = m := by
  simpa only [smul_eq_mul] using ((integral_gaussianReal_eq_integral_smul
    (μ:=m) (f:=fun x : ℝ => x) hv).symm.trans integral_id_gaussianReal)

private theorem pdf_second_zero {v : ℝ≥0} (hv : v≠0) :
    (∫ x : ℝ, gaussianPDFReal 0 v x*x^2) = (v:ℝ) := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  have hm : AEMeasurable (fun x : ℝ => x) (gaussianReal 0 v) := measurable_id.aemeasurable
  rw [variance_eq_integral hm,integral_id_gaussianReal] at h
  simp only [sub_zero] at h
  simpa only [smul_eq_mul] using
    ((integral_gaussianReal_eq_integral_smul (μ:=0) (f:=fun x : ℝ => x^2) hv).symm.trans h)

theorem loopPairDensity_mass {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    (∫ x : ℝ, ∫ y : ℝ, loopPairDensity Ω s t x y) = 1 := by
  simp_rw [loopPairDensity_gaussian hΩ hs ht,integral_const_mul,
    integral_gaussianPDFReal_eq_one _ (rateVariance_ne (coalA_pos hΩ hs ht)),
    mul_one,integral_gaussianPDFReal_eq_one _ (rateVariance_ne (diagRate_pos hΩ (add_pos hs ht)))]

theorem loopPairDensity_meanL {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    (∫ x : ℝ, ∫ y : ℝ, loopPairDensity Ω s t x y*x) = 0 := by
  simp_rw [loopPairDensity_gaussian hΩ hs ht, mul_right_comm _ _ (_:ℝ),
    integral_const_mul,
    integral_gaussianPDFReal_eq_one _ (rateVariance_ne (coalA_pos hΩ hs ht)),
    mul_one, pdf_mean 0 (rateVariance_ne (diagRate_pos hΩ (add_pos hs ht)))]

theorem loopPairDensity_covariance {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    (∫ x : ℝ, ∫ y : ℝ, loopPairDensity Ω s t x y*x*y) =
      (sh Ω s+sh Ω t)/(2*Ω*(ch Ω (s+t)-1)) := by
  let q := gaussianPDFReal 0 (rateVariance (diagRate Ω (s+t)))
  let r := loopRatio Ω s t
  let v := rateVariance (coalA Ω s t)
  have hv : v≠0 := rateVariance_ne (coalA_pos hΩ hs ht)
  have hd := diagRate_pos hΩ (add_pos hs ht)
  have h0 (x y : ℝ) : loopPairDensity Ω s t x y*x*y =
      (q x*x)*(gaussianPDFReal (r*x) v y*y) := by
    rw [loopPairDensity_gaussian hΩ hs ht]
    dsimp only [q,r,v]
    ring
  have hInner (x : ℝ) : (∫ y, loopPairDensity Ω s t x y*x*y) = (q x*x)*(r*x) := by
    simp_rw [h0]
    rw [integral_const_mul, pdf_mean (r*x) hv]
  have he (x : ℝ) : q x*x*(r*x) = r*(q x*x^2) := by ring
  simp_rw [hInner,he]
  rw [integral_const_mul]
  have hq : (∫ x : ℝ, q x*x^2) = (rateVariance (diagRate Ω (s+t)):ℝ) :=
    pdf_second_zero (rateVariance_ne hd)
  rw [hq,rateVariance_coe hd]
  have hS : 0<sh Ω (s+t) := Real.sinh_pos_iff.mpr (mul_pos hΩ (add_pos hs ht))
  have hC : 0<ch Ω (s+t)-1 := sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hΩ (add_pos hs ht)).ne')
  unfold r loopRatio diagRate halfRatio
  change (sh Ω s+sh Ω t)/sh Ω (s+t)*(1/(2*(Ω*((ch Ω (s+t)-1)/sh Ω (s+t))))) = _
  field_simp [hS.ne',hC.ne',hΩ.ne']

#print axioms loopPairDensity_gaussian
#print axioms loopPairDensity_mass
#print axioms loopPairDensity_covariance

end SK.PhysicalRenewal.Mehl
