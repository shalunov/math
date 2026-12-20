module

public import SKMehlerSemigroup
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace SK.PhysicalRenewal.Mehl

def rateVariance (a : ℝ) : ℝ≥0 := Real.toNNReal (1/(2*a))

theorem gaussianPDFReal_rate {a : ℝ} (ha : 0<a) (m x : ℝ) :
    gaussianPDFReal m (rateVariance a) x =
      Real.sqrt (a/Real.pi)*Real.exp (-a*(x-m)^2) := by
  have hi : (0:ℝ)≤1/(2*a) := by positivity
  unfold gaussianPDFReal rateVariance
  rw [Real.coe_toNNReal _ hi, ←Real.sqrt_inv]
  have h₁ : (2*Real.pi*(1/(2*a)))⁻¹ = a/Real.pi := by
    field_simp [ha.ne',Real.pi_ne_zero]
  have h₂ : -(x-m)^2/(2*(1/(2*a))) = -a*(x-m)^2 := by
    field_simp [ha.ne']
  rw [h₁,h₂]

/-- The two exact Mehler heat factors at a genuine intermediate cut factor
as the uncut propagator times the pinned Gaussian density. No lattice or
normalized-Haar factors occur. -/
theorem kernel_pinned_cut {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) (x y z : ℝ) :
    kernel Ω s x z * kernel Ω t z y =
      kernel Ω (s+t) x y *
        gaussianPDFReal (coalMean Ω s t x y) (rateVariance (coalA Ω s t)) z := by
  have ha := coalA_pos hΩ hs ht
  have hp := Real.pi_pos
  have hR : Real.sqrt (Real.pi/coalA Ω s t)*Real.sqrt (coalA Ω s t/Real.pi)=1 := by
    rw [← Real.sqrt_mul (by positivity : 0≤Real.pi/coalA Ω s t)]
    rw [show (Real.pi/coalA Ω s t)*(coalA Ω s t/Real.pi)=1 by field_simp [ha.ne',hp.ne']]
    exact Real.sqrt_one
  have hn : normalizer Ω s*normalizer Ω t =
      normalizer Ω (s+t)*Real.sqrt (coalA Ω s t/Real.pi) := by
    rw [← normalizer_coal hΩ hs ht, mul_assoc, hR, mul_one]
  rw [kernel_coal_point hΩ hs ht, gaussianPDFReal_rate ha, kernel, hn]
  ring

/-- Shifted physical oscillator semigroup, with its energy offset kept. -/
theorem drivenKernel_convolution {Ω s t : ℝ} (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) (f x y : ℝ) :
    (∫ z : ℝ, drivenKernel Ω s f x z * drivenKernel Ω t f z y) =
      drivenKernel Ω (s+t) f x y := by
  let a := center Ω f
  have h (z : ℝ) : drivenKernel Ω s f x z*drivenKernel Ω t f z y =
      (Real.exp (s*f^2/(2*Ω^2))*Real.exp (t*f^2/(2*Ω^2))) *
        (kernel Ω s (x-a) (z-a)*kernel Ω t (z-a) (y-a)) := by
    unfold drivenKernel
    change (Real.exp _ * kernel Ω s (x-a) (z-a))*(Real.exp _*kernel Ω t (z-a) (y-a)) = _
    ring
  simp_rw [h]
  rw [integral_const_mul]
  have ht' := integral_sub_right_eq_self (μ:=volume)
    (fun z : ℝ => kernel Ω s (x-a) z * kernel Ω t z (y-a)) a
  change (∫ z : ℝ, kernel Ω s (x-a) (z-a) * kernel Ω t (z-a) (y-a)) =
    (∫ z : ℝ, kernel Ω s (x-a) z * kernel Ω t z (y-a)) at ht'
  rw [ht',kernel_convolution hΩ hs ht]
  rw [drivenKernel, ← Real.exp_add]
  congr 2
  ring

def integratedBridgeLaw (Ω t x y : ℝ) : Measure ℝ :=
  gaussianReal (integratedBridgeMean Ω t x y) (Real.toNNReal (integratedBridgeVariance Ω t))

/-- Exact source integration against the pinned Gaussian bridge mode. -/
theorem drivenKernel_bridge_mgf {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f x y : ℝ) :
    drivenKernel Ω t f x y =
      kernel Ω t x y * (∫ q, Real.exp (f*q) ∂integratedBridgeLaw Ω t x y) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ:=integratedBridgeMean Ω t x y)
    (v:=Real.toNNReal (integratedBridgeVariance Ω t))) f
  change (∫ q, Real.exp (f*q) ∂integratedBridgeLaw Ω t x y) =
    Real.exp (integratedBridgeMean Ω t x y*f+
      (Real.toNNReal (integratedBridgeVariance Ω t):ℝ)*f^2/2) at h
  rw [Real.coe_toNNReal _ (integratedBridgeVariance_nonneg hΩ ht)] at h
  rw [h,drivenKernel_source hΩ ht]
  congr 2
  ring

/-- All segments of a finite spin history keep the actual force coupled to
its prescribed interval; the exact oscillator bridge integration factors,
with no Gaussian source being used as the spin law. -/
theorem piecewise_driven_bridge_mgf {ι : Type*} (I : Finset ι) {Ω : ℝ} (hΩ : 0<Ω)
    (τ f x y : ι → ℝ) (hτ : ∀ i ∈ I, 0<τ i) :
    (∏ i ∈ I, drivenKernel Ω (τ i) (f i) (x i) (y i)) =
      (∏ i ∈ I, kernel Ω (τ i) (x i) (y i)) *
      (∏ i ∈ I, ∫ q, Real.exp (f i*q) ∂integratedBridgeLaw Ω (τ i) (x i) (y i)) := by
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => drivenKernel_bridge_mgf hΩ (hτ i hi) (f i) (x i) (y i)

#print axioms kernel_pinned_cut
#print axioms drivenKernel_convolution
#print axioms drivenKernel_bridge_mgf
#print axioms piecewise_driven_bridge_mgf

end SK.PhysicalRenewal.Mehl
