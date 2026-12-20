module

public import SKMehlerGenerator
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

def sh (Ω t : ℝ) := Real.sinh (Ω*t)
def ch (Ω t : ℝ) := Real.cosh (Ω*t)
def coalA (Ω s t : ℝ) := cA Ω s + cA Ω t

private theorem sh_pos {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) : 0<sh Ω t :=
  Real.sinh_pos_iff.mpr (mul_pos hΩ ht)

private theorem sh_add (Ω s t : ℝ) :
    sh Ω (s+t)=sh Ω s*ch Ω t+ch Ω s*sh Ω t := by
  unfold sh ch
  rw [mul_add, Real.sinh_add]

private theorem ch_add (Ω s t : ℝ) :
    ch Ω (s+t)=ch Ω s*ch Ω t+sh Ω s*sh Ω t := by
  unfold sh ch
  rw [mul_add, Real.cosh_add]

theorem coalA_formula {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    coalA Ω s t = Ω * sh Ω (s+t)/(2*sh Ω s*sh Ω t) := by
  have hS := sh_pos hΩ hs
  have hT := sh_pos hΩ ht
  change Ω*ch Ω s/(2*sh Ω s)+Ω*ch Ω t/(2*sh Ω t) = _
  rw [sh_add]
  field_simp [hS.ne',hT.ne']
  ring

theorem normalizer_coal {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    normalizer Ω s*normalizer Ω t*Real.sqrt (Real.pi/coalA Ω s t) =
      normalizer Ω (s+t) := by
  have hS := sh_pos hΩ hs
  have hT := sh_pos hΩ ht
  have hU := sh_pos hΩ (add_pos hs ht)
  have hp := Real.pi_pos
  change Real.sqrt (Ω/(2*Real.pi*sh Ω s))*Real.sqrt (Ω/(2*Real.pi*sh Ω t))*
    Real.sqrt (Real.pi/coalA Ω s t) = Real.sqrt (Ω/(2*Real.pi*sh Ω (s+t)))
  rw [← Real.sqrt_mul (by positivity : 0≤Ω/(2*Real.pi*sh Ω s)),
    ← Real.sqrt_mul (by positivity : 0≤Ω/(2*Real.pi*sh Ω s)*(Ω/(2*Real.pi*sh Ω t)))]
  congr 1
  rw [coalA_formula hΩ hs ht]
  field_simp [hΩ.ne',hS.ne',hT.ne',hU.ne',hp.ne']

private theorem ch_sh_relation (Ω s t : ℝ) :
    ch Ω s*sh Ω (s+t)-sh Ω t = sh Ω s*ch Ω (s+t) := by
  have hi : ch Ω s ^ 2 - sh Ω s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (Ω*s)
  rw [sh_add,ch_add]
  linear_combination (sh Ω t)*hi

private theorem coal_drop_left {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    cA Ω s - cB Ω s ^ 2/(4*coalA Ω s t) = cA Ω (s+t) := by
  have hS := sh_pos hΩ hs
  have hT := sh_pos hΩ ht
  have hU := sh_pos hΩ (add_pos hs ht)
  rw [coalA_formula hΩ hs ht]
  change Ω*ch Ω s/(2*sh Ω s)-(Ω/sh Ω s)^2/
    (4*(Ω*sh Ω (s+t)/(2*sh Ω s*sh Ω t))) = Ω*ch Ω (s+t)/(2*sh Ω (s+t))
  calc
    _ = (Ω/(2*sh Ω s))*(ch Ω s-sh Ω t/sh Ω (s+t)) := by
      field_simp [hΩ.ne',hS.ne',hT.ne',hU.ne']
      ring
    _ = (Ω/(2*sh Ω s))*(sh Ω s*ch Ω (s+t)/sh Ω (s+t)) := by
      congr 1
      apply (eq_div_iff hU.ne').mpr
      rw [sub_mul,div_mul_cancel₀ _ hU.ne',ch_sh_relation]
    _ = _ := by field_simp [hS.ne',hU.ne']

private theorem coal_drop_right {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    cA Ω t - cB Ω t ^ 2/(4*coalA Ω s t) = cA Ω (s+t) := by
  simpa only [coalA, add_comm (cA Ω t), add_comm t s] using coal_drop_left hΩ ht hs

private theorem coal_cross {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    cB Ω s*cB Ω t/(2*coalA Ω s t) = cB Ω (s+t) := by
  have hS := sh_pos hΩ hs
  have hT := sh_pos hΩ ht
  have hU := sh_pos hΩ (add_pos hs ht)
  rw [coalA_formula hΩ hs ht]
  change (Ω/sh Ω s)*(Ω/sh Ω t)/(2*(Ω*sh Ω (s+t)/(2*sh Ω s*sh Ω t))) = Ω/sh Ω (s+t)
  field_simp [hΩ.ne',hS.ne',hT.ne',hU.ne']

theorem coalA_pos {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    0<coalA Ω s t := by
  rw [coalA_formula hΩ hs ht]
  have hS := sh_pos hΩ hs
  have hT := sh_pos hΩ ht
  have hU := sh_pos hΩ (add_pos hs ht)
  positivity

def coalMean (Ω s t x y : ℝ) :=
  (cB Ω s*x + cB Ω t*y)/(2*coalA Ω s t)

private theorem exponents_coal {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t)
    (x y z : ℝ) :
    exponent Ω s x z + exponent Ω t z y =
      exponent Ω (s+t) x y - coalA Ω s t*(z-coalMean Ω s t x y)^2 := by
  have hA := coalA_pos hΩ hs ht
  have hl := coal_drop_left hΩ hs ht
  have hr := coal_drop_right hΩ hs ht
  have hc := coal_cross hΩ hs ht
  rw [exponent_alt,exponent_alt,exponent_alt]
  have he : -cA Ω s*(x^2+z^2)+cB Ω s*x*z+
        (-cA Ω t*(z^2+y^2)+cB Ω t*z*y) =
      -(cA Ω s-(cB Ω s)^2/(4*coalA Ω s t))*x^2-
        (cA Ω t-(cB Ω t)^2/(4*coalA Ω s t))*y^2+
        (cB Ω s*cB Ω t/(2*coalA Ω s t))*x*y
        - coalA Ω s t*(z-coalMean Ω s t x y)^2 := by
    unfold coalMean
    field_simp [hA.ne']
    unfold coalA
    ring
  rw [he,hl,hr,hc]
  ring

theorem kernel_coal_point {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t)
    (x y z : ℝ) :
    kernel Ω s x z * kernel Ω t z y =
      (normalizer Ω s*normalizer Ω t*Real.exp (exponent Ω (s+t) x y))*
      Real.exp (-coalA Ω s t*(z-coalMean Ω s t x y)^2) := by
  unfold kernel
  calc
    _ = (normalizer Ω s*normalizer Ω t)*
        Real.exp (exponent Ω s x z+exponent Ω t z y) := by rw [Real.exp_add]; ring
    _ = _ := by
      rw [exponents_coal hΩ hs ht, sub_eq_add_neg, Real.exp_add]
      ring

/-- Exact real-space semigroup law for the continuum oscillator. -/
theorem kernel_convolution {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t)
    (x y : ℝ) :
    (∫ z : ℝ, kernel Ω s x z*kernel Ω t z y) = kernel Ω (s+t) x y := by
  simp_rw [kernel_coal_point hΩ hs ht]
  rw [integral_const_mul]
  have he := integral_sub_right_eq_self (μ:=volume)
      (fun z : ℝ => Real.exp (-coalA Ω s t*z^2)) (coalMean Ω s t x y)
  change (∫ z : ℝ, Real.exp (-coalA Ω s t*(z-coalMean Ω s t x y)^2)) =
    (∫ z : ℝ, Real.exp (-coalA Ω s t*z^2)) at he
  rw [he, integral_gaussian, kernel]
  rw [mul_right_comm,normalizer_coal hΩ hs ht]

#print axioms kernel_convolution

end SK.PhysicalRenewal.Mehl
