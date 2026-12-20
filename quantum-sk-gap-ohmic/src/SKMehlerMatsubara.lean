module

public import SKMehlerLoop
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

def loopGreen (Ω β t : ℝ) :=
  Real.cosh (Ω*(t-β/2))/(2*Ω*Real.sinh (Ω*β/2))

def loopGreenPrime (Ω β t : ℝ) :=
  Real.sinh (Ω*(t-β/2))/(2*Real.sinh (Ω*β/2))

def matsubara (β : ℝ) (k : ℤ) := (k:ℝ)*(2*Real.pi)/β

theorem loopPairDensity_covariance_green {Ω s t : ℝ}
    (hΩ : 0<Ω) (hs : 0<s) (ht : 0<t) :
    (∫ x : ℝ, ∫ y : ℝ, loopPairDensity Ω s t x y*x*y) = loopGreen Ω (s+t) s := by
  rw [loopPairDensity_covariance hΩ hs ht]
  let a := Ω*(s+t)/2
  let b := Ω*(s-(s+t)/2)
  have ha : 0<a := by dsimp [a]; positivity
  have hsa := Real.sinh_pos_iff.mpr ha
  have h1 : Ω*s=a+b := by dsimp [a,b]; ring
  have h2 : Ω*t=a-b := by dsimp [a,b]; ring
  have h3 : Ω*(s+t)=2*a := by dsimp [a]; ring
  have hx : Real.sinh (Ω*s)+Real.sinh (Ω*t) = 2*Real.sinh a*Real.cosh b := by
    rw [h1,h2,Real.sinh_add,sub_eq_add_neg,Real.sinh_add,Real.sinh_neg,Real.cosh_neg]
    ring
  have hy : Real.cosh (Ω*(s+t))-1 = 2*Real.sinh a^2 := by
    rw [h3,Real.cosh_two_mul]
    nlinarith only [Real.cosh_sq_sub_sinh_sq a]
  change (Real.sinh (Ω*s)+Real.sinh (Ω*t))/(2*Ω*(Real.cosh (Ω*(s+t))-1)) =
    Real.cosh b/(2*Ω*Real.sinh a)
  rw [hx,hy]
  field_simp [hΩ.ne',hsa.ne']

theorem loopGreen_nonneg {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (t : ℝ) :
    0 ≤ loopGreen Ω β t := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0<Ω*β/2)
  unfold loopGreen
  exact div_nonneg (Real.cosh_pos _).le (by positivity)

private theorem qtime (Ω β t : ℝ) :
    HasDerivAt (fun u => Ω*(u-β/2)) Ω t := by
  simpa using ((hasDerivAt_id t).sub_const (β/2)).const_mul Ω

theorem hasDerivAt_loopGreen {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (t : ℝ) :
    HasDerivAt (loopGreen Ω β) (loopGreenPrime Ω β t) t := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0<Ω*β/2)
  have h := ((Real.hasDerivAt_cosh (Ω*(t-β/2))).comp t (qtime Ω β t)).div_const
    (2*Ω*Real.sinh (Ω*β/2))
  refine h.congr_deriv ?_
  unfold loopGreenPrime
  field_simp [hΩ.ne',hs.ne']

theorem hasDerivAt_loopGreenPrime {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (t : ℝ) :
    HasDerivAt (loopGreenPrime Ω β) (Ω^2*loopGreen Ω β t) t := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0<Ω*β/2)
  have h := ((Real.hasDerivAt_sinh (Ω*(t-β/2))).comp t (qtime Ω β t)).div_const
    (2*Real.sinh (Ω*β/2))
  refine h.congr_deriv ?_
  unfold loopGreen
  field_simp [hΩ.ne',hs.ne']

theorem loopGreenPrime_start {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) :
    loopGreenPrime Ω β 0 = -(1:ℝ)/2 := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0<Ω*β/2)
  unfold loopGreenPrime
  rw [show Ω*(0-β/2)=-(Ω*β/2) by ring,Real.sinh_neg]
  field_simp [hs.ne']

theorem loopGreenPrime_end {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) :
    loopGreenPrime Ω β β = (1:ℝ)/2 := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0<Ω*β/2)
  unfold loopGreenPrime
  rw [show Ω*(β-β/2)=Ω*β/2 by ring]
  field_simp [hs.ne']

private theorem phaseDeriv (w t : ℝ) :
    HasDerivAt (fun u : ℝ => w*u) w t := by
  simpa using (hasDerivAt_id t).const_mul w

theorem wronskian_deriv {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (w t : ℝ) :
    HasDerivAt
      (fun u => loopGreenPrime Ω β u*Real.cos (w*u) + w*loopGreen Ω β u*Real.sin (w*u))
      ((Ω^2+w^2)*(loopGreen Ω β t*Real.cos (w*t))) t := by
  have hc := (Real.hasDerivAt_cos (w*t)).comp t (phaseDeriv w t)
  have hs := (Real.hasDerivAt_sin (w*t)).comp t (phaseDeriv w t)
  have h := ((hasDerivAt_loopGreenPrime hΩ hb t).mul hc).add
    (((hasDerivAt_loopGreen hΩ hb t).const_mul w).mul hs)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- Every physical Matsubara cosine eigenvalue of the actual Mehler
oscillator circle covariance. The endpoint derivative jump is exactly one,
so no extra β or oscillator-frequency factor appears. -/
theorem loopGreen_matsubara {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (k : ℤ) :
    (∫ t in 0..β, loopGreen Ω β t*Real.cos (matsubara β k*t)) =
      1/(Ω^2+(matsubara β k)^2) := by
  let w := matsubara β k
  have hw : w*β=(k:ℝ)*(2*Real.pi) := by
    unfold w matsubara
    field_simp [hb.ne']
  have hc : Real.cos (w*β)=1 := by rw [hw, Real.cos_int_mul_two_pi]
  have hs : Real.sin (w*β)=0 := by
    rw [hw]
    simpa only [sub_zero,Real.sin_zero,neg_zero] using Real.sin_int_mul_two_pi_sub 0 k
  let F (u : ℝ) := loopGreenPrime Ω β u*Real.cos (w*u)+w*loopGreen Ω β u*Real.sin (w*u)
  have hh : Continuous (fun t => (Ω^2+w^2)*(loopGreen Ω β t*Real.cos (w*t))) := by
    unfold loopGreen
    fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (fun t _ => wronskian_deriv hΩ hb w t) (hh.intervalIntegrable 0 β)
  have hF : F β-F 0=1 := by
    unfold F
    rw [hc,hs,mul_zero,mul_one,add_zero,loopGreenPrime_end hΩ hb]
    rw [mul_zero w,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero,loopGreenPrime_start hΩ hb]
    norm_num
  rw [hF,intervalIntegral.integral_const_mul] at hI
  apply (eq_div_iff (by positivity : Ω^2+w^2≠0)).mpr
  rw [mul_comm]
  exact hI

#print axioms loopPairDensity_covariance_green
#print axioms loopGreen_matsubara

end SK.PhysicalRenewal.Mehl
