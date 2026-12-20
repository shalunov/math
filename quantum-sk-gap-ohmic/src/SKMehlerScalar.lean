module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

def normalizer (Ω t : ℝ) := Real.sqrt (Ω/(2*Real.pi*Real.sinh (Ω*t)))

def exponent (Ω t x y : ℝ) :=
  -Ω*(Real.cosh (Ω*t)*(x^2+y^2)-2*x*y)/(2*Real.sinh (Ω*t))

/-- Scalar unit-mass Mehler heat kernel, against physical Lebesgue measure. -/
def kernel (Ω t x y : ℝ) := normalizer Ω t * Real.exp (exponent Ω t x y)

def center (Ω f : ℝ) := f/Ω^2

/-- Heat kernel with the actual constant linear potential -fQ. -/
def drivenKernel (Ω t f x y : ℝ) :=
  Real.exp (t*f^2/(2*Ω^2)) * kernel Ω t (x-center Ω f) (y-center Ω f)

def halfRatio (u : ℝ) := (Real.cosh u-1)/Real.sinh u

def integratedBridgeMean (Ω t x y : ℝ) :=
  (x+y)*halfRatio (Ω*t)/Ω

/-- Free pinned bridge variance of the physical time integral. -/
def integratedBridgeVariance (Ω t : ℝ) :=
  t/Ω^2 - 2*halfRatio (Ω*t)/Ω^3

theorem kernel_pos {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y : ℝ) :
    0 < kernel Ω t x y := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  unfold kernel normalizer
  positivity

theorem kernel_symm (Ω t x y : ℝ) : kernel Ω t x y = kernel Ω t y x := by
  unfold kernel exponent
  congr 2
  ring

theorem halfRatio_eq (u : ℝ) (hu : 0<u) :
    halfRatio u = Real.sinh (u/2)/Real.cosh (u/2) := by
  have hs := Real.sinh_pos_iff.mpr (half_pos hu)
  have hc := Real.cosh_pos (u/2)
  have hi := Real.cosh_sq_sub_sinh_sq (u/2)
  have hC := Real.cosh_two_mul (u/2)
  have hS := Real.sinh_two_mul (u/2)
  rw [show 2*(u/2)=u by ring] at hC hS
  unfold halfRatio
  rw [hC,hS,show Real.cosh (u/2)^2 + Real.sinh (u/2)^2 - 1 = 2*Real.sinh (u/2)^2 by nlinarith only [hi]]
  field_simp [hs.ne',hc.ne']

theorem sinh_le_time_cosh (u : ℝ) (hu : 0≤u) :
    Real.sinh u ≤ u*Real.cosh u := by
  let f := fun x : ℝ => x*Real.cosh x-Real.sinh x
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · exact ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn
    · intro x hx
      rw [interior_Ici,mem_Ioi] at hx
      have h := ((((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x))).sub
        (Real.hasDerivAt_sinh x)).deriv
      change 0 ≤ deriv (fun x : ℝ => x*Real.cosh x-Real.sinh x) x
      have h' : deriv (fun z : ℝ => z*Real.cosh z-Real.sinh z) x =
          1*Real.cosh x+x*Real.sinh x-Real.cosh x := h
      rw [h']
      have hnn := mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
      linarith
  have h := hm (a:=0) (b:=u) (by simp) hu hu
  dsimp [f] at h
  simp only [zero_mul,Real.sinh_zero,sub_zero] at h
  exact sub_nonneg.mp h

theorem integratedBridgeVariance_nonneg {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    0 ≤ integratedBridgeVariance Ω t := by
  have hu := mul_pos hΩ ht
  have hh : halfRatio (Ω*t) ≤ Ω*t/2 := by
    rw [halfRatio_eq _ hu]
    exact (div_le_iff₀ (Real.cosh_pos _)).mpr (sinh_le_time_cosh _ (half_pos hu).le)
  unfold integratedBridgeVariance
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity : 0<Ω^3)).mpr
  calc
    2*halfRatio (Ω*t) ≤ Ω*t := by linarith
    _ = (t/Ω^2)*Ω^3 := by field_simp [hΩ.ne']

theorem drivenKernel_source {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f x y : ℝ) :
    drivenKernel Ω t f x y =
      kernel Ω t x y *
        Real.exp (f*integratedBridgeMean Ω t x y +
          f^2*integratedBridgeVariance Ω t/2) := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  unfold drivenKernel kernel
  rw [mul_left_comm _ (normalizer Ω t), ←Real.exp_add, mul_assoc, ←Real.exp_add]
  congr 2
  unfold exponent integratedBridgeMean integratedBridgeVariance halfRatio center
  field_simp [hΩ.ne',hs.ne']
  ring

def diagRate (Ω t : ℝ) := Ω * halfRatio (Ω*t)

theorem diagRate_pos {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    0 < diagRate Ω t := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have hc := Real.one_lt_cosh.mpr (mul_pos hΩ ht).ne'
  unfold diagRate halfRatio
  positivity

theorem kernel_diagonal (Ω t x : ℝ) :
    kernel Ω t x x = normalizer Ω t * Real.exp (-diagRate Ω t*x^2) := by
  unfold kernel exponent diagRate halfRatio
  congr 2
  ring

theorem kernel_diag_integrable {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    Integrable (fun x => kernel Ω t x x) := by
  simp_rw [kernel_diagonal]
  exact (integrable_exp_neg_mul_sq (diagRate_pos hΩ ht)).const_mul _

theorem kernel_trace_raw (Ω t : ℝ) :
    (∫ x : ℝ, kernel Ω t x x) =
      normalizer Ω t * Real.sqrt (Real.pi / diagRate Ω t) := by
  simp_rw [kernel_diagonal]
  rw [integral_const_mul,integral_gaussian]

/-- Exact diagonal trace normalization on the physical oscillator circle. -/
theorem kernel_trace {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    (∫ x : ℝ, kernel Ω t x x) = (2*Real.sinh (Ω*t/2))⁻¹ := by
  have hu := mul_pos hΩ ht
  have hs := Real.sinh_pos_iff.mpr hu
  have hc := Real.one_lt_cosh.mpr hu.ne'
  have hs2 := Real.sinh_pos_iff.mpr (half_pos hu)
  rw [kernel_trace_raw,normalizer,←Real.sqrt_mul (by positivity : 0≤Ω/(2*Real.pi*Real.sinh (Ω*t)))]
  have hA : Ω/(2*Real.pi*Real.sinh (Ω*t)) * (Real.pi/diagRate Ω t) =
      1/(2*(Real.cosh (Ω*t)-1)) := by
    unfold diagRate halfRatio
    field_simp [hΩ.ne',hs.ne',Real.pi_ne_zero,(sub_pos.mpr hc).ne']
  rw [hA]
  have hi := Real.cosh_sq_sub_sinh_sq (Ω*t/2)
  have hB : 2*(Real.cosh (Ω*t)-1) = (2*Real.sinh (Ω*t/2))^2 := by
    nth_rewrite 1 [show Ω*t=2*(Ω*t/2) by ring]
    rw [Real.cosh_two_mul]
    nlinarith
  rw [hB,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,Real.sqrt_sq_eq_abs,
    abs_of_pos (by positivity : 0<2*Real.sinh (Ω*t/2)),one_div]

#print axioms drivenKernel_source
#print axioms integratedBridgeVariance_nonneg
#print axioms kernel_trace

end SK.PhysicalRenewal.Mehl
