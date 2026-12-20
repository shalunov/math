module

public import SKOriginalCommonRingGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open MeasureTheory Finset Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
variable {m : ℕ}

def cubicFreeEndpointWeight (Ω : ℝ) (d : Fin (m+1)→ℝ) (x : Fin (m+1)→ℝ) : ℝ :=
  ∏ j,kernel Ω (d j) (x j) (x (finRotate (m+1) j))

def cubicDrivenEndpointWeight (Ω : ℝ) (d f : Fin (m+1)→ℝ) (x : Fin (m+1)→ℝ) : ℝ :=
  ∏ j,drivenKernel Ω (d j) (f j) (x j) (x (finRotate (m+1) j))

private theorem cubic_weight_free_density {Ω : ℝ} (hΩ : 0<Ω) (d : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (x : Fin (m+1)→ℝ) :
    cubicFreeEndpointWeight Ω d x = (∏ j, normalizer Ω (d j)) *
      Real.exp (-(calendarPrecision Ω d (finRotate (m+1)) x x)/2) := by
  have h := physical_cycle_exact_density hΩ d (fun _ => 0) hd (finRotate (m+1)) x
  unfold calendarEndpointSource calendarPinnedVariance drivenKernel at h
  simpa only [cubicFreeEndpointWeight,zero_mul,zero_pow two_ne_zero,mul_zero,zero_div,Real.exp_zero,
    one_mul,Finset.sum_const_zero,add_zero,center,sub_zero] using h

/-- Exact one-endpoint MGF of the unforced original physical circle, in
unnormalized form. The variance is the actual inverse-precision diagonal. -/
theorem original_free_root_mgf {Ω : ℝ} (hΩ : 0<Ω) (d : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (r : Fin (m+1)) (s : ℝ) :
    (∫ x, Real.exp (s*x r)*cubicFreeEndpointWeight Ω d x) =
      Real.exp (s^2*loopGreen Ω (∑ j,d j) 0/2)*(∫ x,cubicFreeEndpointWeight Ω d x) := by
  let A := calendarPrecision Ω d (finRotate (m+1))
  let C := ∏ j,normalizer Ω (d j)
  let G (j : Fin (m+1)) := loopGreen Ω (∑ k,d k) (actualRootedTime d r j)
  let z := s • G
  have hR (x : Fin (m+1)→ℝ) : A z x = s*x r := by
    change calendarPrecision Ω d (finRotate (m+1)) (s • G) x=_
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,actual_calendar_green_inverse hΩ d hd r]
  have hD : A z z=s^2*loopGreen Ω (∑ j,d j) 0 := by
    rw [hR z]
    change s*(s*loopGreen Ω (∑ k,d k) (actualRootedTime d r r))=_
    have hr : actualRootedTime d r r=0 := (actualRootedPeriodicClock d r).start
    rw [hr]
    ring
  have hW (x : Fin (m+1)→ℝ) : cubicFreeEndpointWeight Ω d x=C*Real.exp (-(A x x)/2) :=
    cubic_weight_free_density hΩ d hd x
  have hm (x : Fin (m+1)→ℝ) :
      Real.exp (s*x r)*cubicFreeEndpointWeight Ω d x =
        C*(1*Real.exp (-(A x x)/2+A z x)) := by
    rw [hW x,hR x,Real.exp_add]
    ring
  simp_rw [hm]
  rw [integral_const_mul,gaussian_endpoint_tilt_translate A
    (calendarPrecision_symm Ω d (finRotate (m+1))) z (fun _=>1),hD]
  simp_rw [one_mul,hW,integral_const_mul]
  ring

/-- Exact conditional scalar oscillator endpoint generating law on one
literal driven calendar. The mean is the checked continuous force shift,
and the covariance at a single endpoint is unchanged. -/
theorem original_driven_root_mgf {Ω : ℝ} (hΩ : 0<Ω)
    (d f : Fin (m+1)→ℝ) (hd : ∀ j,0<d j) (r : Fin (m+1)) (s : ℝ) :
    (∫ x,Real.exp (s*x r)*cubicDrivenEndpointWeight Ω d f x) =
      Real.exp (s*actualCalendarForceShift Ω d f r+
        s^2*loopGreen Ω (∑ j,d j) 0/2)*(∫ x,cubicDrivenEndpointWeight Ω d f x) := by
  let z := actualCalendarForceShift Ω d f
  let C := Real.exp ((∑ i,∑ j,f i*f j*actualContinuousGreenBlock Ω d i j)/2)
  have ht := actual_calendar_continuous_force_tilt hΩ d f hd (fun x => Real.exp (s*x r))
  have h0 := actual_calendar_continuous_force_tilt hΩ d f hd (fun _ => 1)
  have h1 : (∫ x,cubicDrivenEndpointWeight Ω d f x)=
      C*(∫ x,cubicFreeEndpointWeight Ω d x) := by
    simpa only [cubicDrivenEndpointWeight,cubicFreeEndpointWeight,one_mul,C] using h0
  change (∫ x,Real.exp (s*x r)*cubicDrivenEndpointWeight Ω d f x) =
    C*(∫ x,Real.exp (s*((x+z) r))*cubicFreeEndpointWeight Ω d x) at ht
  have hF : (∫ x,Real.exp (s*((x+z) r))*cubicFreeEndpointWeight Ω d x) =
      Real.exp (s*z r)*(∫ x,Real.exp (s*x r)*cubicFreeEndpointWeight Ω d x) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change Real.exp (s*((x+z) r))*cubicFreeEndpointWeight Ω d x =
        Real.exp (s*z r)*(Real.exp (s*x r)*cubicFreeEndpointWeight Ω d x)
      rw [Pi.add_apply,mul_add,Real.exp_add]
      ring)
  rw [ht,hF,original_free_root_mgf hΩ d hd r s,h1,Real.exp_add]
  change _ = Real.exp (s*z r)*_*(C*_)
  ring

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_free_root_mgf
#print axioms SK.PhysicalRenewal.Mehl.original_driven_root_mgf
