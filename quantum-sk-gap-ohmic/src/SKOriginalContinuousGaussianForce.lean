module

public import SKMehlerBridge
public import SKMehlerMatsubara
public import SKActualCalendarForceTilt
public import SKFiniteSpatialCoherent
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import SKOriginalFockSeries
public import SKOrderedOperatorCut
public import SKOriginalCalendarAbsoluteBound

@[expose] public section


-- SOURCE SEGMENT SKPinnedContinuousGreen


noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

/-- On the physical interval the Gaussian oscillator bridge interpolates each
endpoint with the corresponding homogeneous Green solution. -/
def bridgeLeft (Ω t u : ℝ) : ℝ := Real.sinh (Ω*(t-u))/Real.sinh (Ω*t)
def bridgeRight (Ω t u : ℝ) : ℝ := Real.sinh (Ω*u)/Real.sinh (Ω*t)

/-- The literal one-dimensional Dirichlet Green covariance on the retained
physical time interval. -/
def bridgePinnedGreen (Ω t u v : ℝ) : ℝ :=
  Real.sinh (Ω*min u v)*Real.sinh (Ω*(t-max u v))/(Ω*Real.sinh (Ω*t))

private theorem hasDerivAt_cosh_clock (Ω b u : ℝ) :
    HasDerivAt (fun v => Real.cosh (Ω*(v-b))) (Ω*Real.sinh (Ω*(u-b))) u := by
  have h : HasDerivAt (fun v => Ω*(v-b)) Ω u := by
    simpa using ((hasDerivAt_id u).sub_const b).const_mul Ω
  have hh := (Real.hasDerivAt_cosh (Ω*(u-b))).comp u h
  change HasDerivAt (fun v => Real.cosh (Ω*(v-b))) (Real.sinh (Ω*(u-b))*Ω) u at hh
  rw [mul_comm] at hh
  exact hh

private theorem integral_sinh_clock {Ω : ℝ} (hΩ : 0<Ω) (a b c : ℝ) :
    (∫ u in a..b,Real.sinh (Ω*(u-c))) =
      (Real.cosh (Ω*(b-c))-Real.cosh (Ω*(a-c)))/Ω := by
  have h (u : ℝ) : HasDerivAt (fun v => Real.cosh (Ω*(v-c))/Ω)
      (Real.sinh (Ω*(u-c))) u := by
    have hh := (hasDerivAt_cosh_clock Ω c u).div_const Ω
    have he : Ω*Real.sinh (Ω*(u-c))/Ω=Real.sinh (Ω*(u-c)) := by field_simp
    rw [he] at hh
    exact hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((Real.continuous_sinh.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
  ring

private theorem integral_sinh_clock_rev {Ω : ℝ} (hΩ : 0<Ω) (a b c : ℝ) :
    (∫ u in a..b,Real.sinh (Ω*(c-u))) =
      (Real.cosh (Ω*(c-a))-Real.cosh (Ω*(c-b)))/Ω := by
  have h (u : ℝ) : HasDerivAt (fun v => -(Real.cosh (Ω*(v-c))/Ω))
      (Real.sinh (Ω*(c-u))) u := by
    have hh := ((hasDerivAt_cosh_clock Ω c u).div_const Ω).neg
    have he : Ω*(c-u)=-(Ω*(u-c)) := by ring
    rw [he,Real.sinh_neg]
    have hd : Ω*Real.sinh (Ω*(u-c))/Ω=Real.sinh (Ω*(u-c)) := by field_simp
    rw [hd] at hh
    exact hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
  rw [show Ω*(a-c)=-(Ω*(c-a)) by ring,show Ω*(b-c)=-(Ω*(c-b)) by ring,
    Real.cosh_neg,Real.cosh_neg]
  ring

theorem bridge_endpoint_interpolation_integral {Ω t : ℝ} (hΩ : 0<Ω) :
    (∫ u in 0..t,bridgeLeft Ω t u) = halfRatio (Ω*t)/Ω ∧
    (∫ u in 0..t,bridgeRight Ω t u) = halfRatio (Ω*t)/Ω := by
  constructor
  · simp only [bridgeLeft,intervalIntegral.integral_div,integral_sinh_clock_rev hΩ,
      sub_zero,sub_self,mul_zero,Real.cosh_zero,halfRatio]
    ring
  · simp only [bridgeRight,intervalIntegral.integral_div]
    rw [show (fun u : ℝ => Real.sinh (Ω*u))=(fun u=>Real.sinh (Ω*(u-0))) from
      funext (fun _=>by simp),integral_sinh_clock hΩ]
    simp only [sub_zero,mul_zero,Real.cosh_zero,halfRatio]
    ring

/-- Actual unit-source pinned profile. The pinned oscillator covariance
loses just the two endpoint interpolation rows, not an assumed elastic
fraction. This is the exact scalar continuous-to-calendar building block. -/
theorem bridge_pinnedGreen_integral {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    (v : ℝ) (hv : v∈Icc 0 t) :
    (∫ u in 0..t,bridgePinnedGreen Ω t u v)=
      (1-bridgeLeft Ω t v-bridgeRight Ω t v)/Ω^2 := by
  have hc : Continuous (fun u => bridgePinnedGreen Ω t u v) := by
    unfold bridgePinnedGreen
    fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 v)
    (hc.intervalIntegrable v t)]
  have hl : (∫ u in 0..v, bridgePinnedGreen Ω t u v)=
      (∫ u in 0..v,Real.sinh (Ω*u))*Real.sinh (Ω*(t-v))/(Ω*Real.sinh (Ω*t)) := by
    rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hv.1] at hu
    change bridgePinnedGreen Ω t u v =
      Real.sinh (Ω*u)*Real.sinh (Ω*(t-v))/(Ω*Real.sinh (Ω*t))
    rw [bridgePinnedGreen,min_eq_left hu.2,max_eq_right hu.2]
  have hr : (∫ u in v..t, bridgePinnedGreen Ω t u v)=
      Real.sinh (Ω*v)*(∫ u in v..t,Real.sinh (Ω*(t-u)))/(Ω*Real.sinh (Ω*t)) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hv.2] at hu
    change bridgePinnedGreen Ω t u v =
      Real.sinh (Ω*v)*Real.sinh (Ω*(t-u))/(Ω*Real.sinh (Ω*t))
    rw [bridgePinnedGreen,min_eq_right hu.1,max_eq_left hu.1]
  have Hzero : (∫ u in 0..v,Real.sinh (Ω*u))=(Real.cosh (Ω*v)-1)/Ω := by
    simpa only [sub_zero,mul_zero,Real.cosh_zero] using integral_sinh_clock hΩ 0 v 0
  rw [hl,hr,Hzero,integral_sinh_clock_rev hΩ]
  simp only [sub_self,mul_zero,Real.cosh_zero,bridgeLeft,bridgeRight]
  have ha : Ω*t=Ω*v+Ω*(t-v) := by ring
  have hb := (Real.sinh_pos_iff.mpr (mul_pos hΩ ht)).ne'
  field_simp [hΩ.ne',hb]
  rw [ha,Real.sinh_add]
  ring

/-- The integrated Dirichlet Green covariance gives the exact pinned
integrated-mode variance already present in the true driven Mehler MGF. -/
theorem bridge_pinnedGreen_double_integral {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    (∫ v in 0..t,∫ u in 0..t,bridgePinnedGreen Ω t u v)=integratedBridgeVariance Ω t := by
  have hg := bridge_endpoint_interpolation_integral hΩ (t:=t)
  have h₁ : Continuous (bridgeLeft Ω t) := by unfold bridgeLeft; fun_prop
  have h₂ : Continuous (bridgeRight Ω t) := by unfold bridgeRight; fun_prop
  have h0 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 t := continuous_const.intervalIntegrable _ _
  calc
    _ = ∫ v in 0..t,(1-bridgeLeft Ω t v-bridgeRight Ω t v)/Ω^2 := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le ht.le] at hv
      exact bridge_pinnedGreen_integral hΩ ht v hv
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
        (h0.sub (h₁.intervalIntegrable _ _)) (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_sub h0 (h₁.intervalIntegrable _ _),hg.1,hg.2,
        intervalIntegral.integral_const]
      simp only [sub_zero,smul_eq_mul,mul_one,integratedBridgeVariance]
      ring

private theorem homogeneous_bridge_cosh {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    (a u : ℝ) :
    Real.cosh (a+Ω*u) =
      bridgeLeft Ω t u*Real.cosh a + bridgeRight Ω t u*Real.cosh (a+Ω*t) := by
  have hs := (Real.sinh_pos_iff.mpr (mul_pos hΩ ht)).ne'
  unfold bridgeLeft bridgeRight
  rw [mul_sub,sub_eq_add_neg,Real.sinh_add,Real.sinh_neg,Real.cosh_neg,
    Real.cosh_add a (Ω*u),Real.cosh_add a (Ω*t)]
  field_simp [hs]
  ring

private theorem homogeneous_bridge_cosh_rev {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    (a u : ℝ) :
    Real.cosh (a-Ω*u) =
      bridgeLeft Ω t u*Real.cosh a + bridgeRight Ω t u*Real.cosh (a-Ω*t) := by
  simpa only [show -a+Ω*u=-(a-Ω*u) by ring,show -a+Ω*t=-(a-Ω*t) by ring,
    Real.cosh_neg] using homogeneous_bridge_cosh hΩ ht (-a) u

/-- The unwrapped periodic Green has an exact even seam defect. Unlike
an unproved covariance identity this follows by scalar hyperbolic
algebra, with the physical derivative jump equal to one. -/
theorem loopGreen_even_defect {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 0<β) (w : ℝ) :
    loopGreen Ω β w - loopGreen Ω β (-w) = -Real.sinh (Ω*w)/Ω := by
  have hs := (Real.sinh_pos_iff.mpr (show 0<Ω*β/2 by positivity)).ne'
  unfold loopGreen
  rw [show Ω*(w-β/2)=Ω*w+(-(Ω*β/2)) by ring,
    show Ω*(-w-β/2)=-(Ω*w+Ω*β/2) by ring,Real.cosh_neg,
    Real.cosh_add,Real.cosh_add,Real.cosh_neg,Real.sinh_neg]
  field_simp [hΩ.ne',hs]
  ring

/-- Continuous same-segment covariance splits into the exact Gaussian
Dirichlet bridge and the endpoint interpolation, with no separate PDE
regularity premise. This holds at the two endpoints as well. -/
theorem continuous_same_segment_green {Ω β t : ℝ}
    (hΩ : 0<Ω) (hβ : 0<β) (ht : 0<t) (u v : ℝ) :
    loopGreen Ω β |u-v| =
      bridgePinnedGreen Ω t u v+
        (bridgeLeft Ω t u*loopGreen Ω β v + bridgeRight Ω t u*loopGreen Ω β (t-v)) := by
  have h (a : ℝ) :
      loopGreen Ω β (a+u) =
        bridgeLeft Ω t u*loopGreen Ω β a + bridgeRight Ω t u*loopGreen Ω β (a+t) := by
    unfold loopGreen
    rw [show Ω*(a+u-β/2)=Ω*(a-β/2)+Ω*u by ring,
      show Ω*(a+t-β/2)=Ω*(a-β/2)+Ω*t by ring,
      homogeneous_bridge_cosh hΩ ht]
    ring
  have h' (a : ℝ) :
      loopGreen Ω β (a-u) =
        bridgeLeft Ω t u*loopGreen Ω β a + bridgeRight Ω t u*loopGreen Ω β (a-t) := by
    unfold loopGreen
    rw [show Ω*(a-u-β/2)=Ω*(a-β/2)-Ω*u by ring,
      show Ω*(a-t-β/2)=Ω*(a-β/2)-Ω*t by ring,
      homogeneous_bridge_cosh_rev hΩ ht]
    ring
  rcases le_total u v with huv|hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv),neg_sub,h',bridgePinnedGreen,min_eq_left huv,max_eq_right huv]
    have hh := loopGreen_even_defect hΩ hβ (t-v)
    rw [neg_sub,neg_div] at hh
    have he : loopGreen Ω β (v-t) = loopGreen Ω β (t-v)+Real.sinh (Ω*(t-v))/Ω := by linarith only [hh]
    rw [he,bridgeRight]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu),sub_eq_neg_add,h,bridgePinnedGreen,min_eq_right hvu,max_eq_left hvu]
    have hh := loopGreen_even_defect hΩ hβ v
    rw [neg_div] at hh
    have he : loopGreen Ω β (-v) = loopGreen Ω β v+Real.sinh (Ω*v)/Ω := by linarith only [hh]
    rw [he,bridgeLeft,show -v+t=t-v by ring]
    ring

/-- For noncrossing rooted calendar coordinates the periodic Green is
homogeneous through the entire interval and is exactly its physical
endpoint interpolation. -/
theorem continuous_non_crossing_green {Ω β t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    (a u : ℝ) :
    loopGreen Ω β (a+u) =
      bridgeLeft Ω t u*loopGreen Ω β a + bridgeRight Ω t u*loopGreen Ω β (a+t) := by
  unfold loopGreen
  rw [show Ω*(a+u-β/2)=Ω*(a-β/2)+Ω*u by ring,
    show Ω*(a+t-β/2)=Ω*(a-β/2)+Ω*t by ring,homogeneous_bridge_cosh hΩ ht]
  ring

theorem continuous_non_crossing_green_reverse {Ω β t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    (a u : ℝ) :
    loopGreen Ω β (a-u) =
      bridgeLeft Ω t u*loopGreen Ω β a + bridgeRight Ω t u*loopGreen Ω β (a-t) := by
  unfold loopGreen
  rw [show Ω*(a-u-β/2)=Ω*(a-β/2)-Ω*u by ring,
    show Ω*(a-t-β/2)=Ω*(a-β/2)-Ω*t by ring,homogeneous_bridge_cosh_rev hΩ ht]
  ring

#print axioms bridge_pinnedGreen_integral
#print axioms bridge_pinnedGreen_double_integral
#print axioms continuous_same_segment_green
#print axioms continuous_non_crossing_green
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKPhysicalCalendarGreenBlocks


noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

private theorem rootedLoopGreen_continuous (Ω β : ℝ) : Continuous (loopGreen Ω β) := by
  unfold loopGreen
  fun_prop

private theorem bridgeLeft_continuous (Ω t : ℝ) : Continuous (bridgeLeft Ω t) := by
  unfold bridgeLeft
  fun_prop

private theorem bridgeRight_continuous (Ω t : ℝ) : Continuous (bridgeRight Ω t) := by
  unfold bridgeRight
  fun_prop

def integratedEndpointCoefficient (Ω t : ℝ) : ℝ := halfRatio (Ω*t)/Ω

private theorem integrate_bridge_interpolate {Ω t : ℝ} (hΩ : 0<Ω) (a b : ℝ) :
    (∫ v in 0..t,bridgeLeft Ω t v*a+bridgeRight Ω t v*b) =
      integratedEndpointCoefficient Ω t*(a+b) := by
  have hl : IntervalIntegrable (fun v => bridgeLeft Ω t v*a) volume 0 t :=
    ((bridgeLeft_continuous Ω t).mul continuous_const).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun v => bridgeRight Ω t v*b) volume 0 t :=
    ((bridgeRight_continuous Ω t).mul continuous_const).intervalIntegrable _ _
  have h := bridge_endpoint_interpolation_integral hΩ (t:=t)
  rw [intervalIntegral.integral_add hl hr,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,h.1,h.2,integratedEndpointCoefficient]
  ring

private theorem integrate_loopGreen_advance {Ω β t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (a : ℝ) :
    (∫ v in 0..t,loopGreen Ω β (a+v)) =
      integratedEndpointCoefficient Ω t*(loopGreen Ω β a+loopGreen Ω β (a+t)) := by
  rw [←integrate_bridge_interpolate hΩ (loopGreen Ω β a) (loopGreen Ω β (a+t))]
  exact intervalIntegral.integral_congr (fun v _ => continuous_non_crossing_green hΩ ht a v)

private theorem integrate_loopGreen_retreat {Ω β t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (a : ℝ) :
    (∫ v in 0..t,loopGreen Ω β (a-v)) =
      integratedEndpointCoefficient Ω t*(loopGreen Ω β a+loopGreen Ω β (a-t)) := by
  rw [←integrate_bridge_interpolate hΩ (loopGreen Ω β a) (loopGreen Ω β (a-t))]
  exact intervalIntegral.integral_congr (fun v _ => continuous_non_crossing_green_reverse hΩ ht a v)

/-- Exact covariance block of two separate physical intervals in cyclic
order. The rooted lift must be chosen to avoid a seam inside either
interval; when it does, this raw hyperbolic identity is the physical one. -/
theorem physical_green_offdiag_block {Ω β x y : ℝ} (hΩ : 0<Ω) (hx : 0<x) (hy : 0<y)
    (a : ℝ) :
    (∫ u in 0..x,∫ v in 0..y,loopGreen Ω β (a+v-u)) =
      integratedEndpointCoefficient Ω x*integratedEndpointCoefficient Ω y*
        (loopGreen Ω β a+loopGreen Ω β (a+y)+loopGreen Ω β (a-x)+loopGreen Ω β (a+y-x)) := by
  have hf : Continuous (fun u => loopGreen Ω β (a-u)) :=
    (rootedLoopGreen_continuous Ω β).comp (continuous_const.sub continuous_id)
  have hg : Continuous (fun u => loopGreen Ω β (a+y-u)) :=
    (rootedLoopGreen_continuous Ω β).comp (continuous_const.sub continuous_id)
  have hi (u : ℝ) :
      (∫ v in 0..y,loopGreen Ω β (a+v-u)) =
        integratedEndpointCoefficient Ω y*(loopGreen Ω β (a-u)+loopGreen Ω β (a+y-u)) := by
    simp_rw [show ∀ z : ℝ,a+z-u=a-u+z by intro z;ring]
    rw [integrate_loopGreen_advance hΩ hy,show a-u+y=a+y-u by ring]
  simp_rw [hi]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integrate_loopGreen_retreat hΩ hx,integrate_loopGreen_retreat hΩ hx]
  ring

/-- Exact continuous diagonal physical covariance block: the true pinned
mode variance plus the covariant endpoint Gaussian contribution. -/
theorem physical_green_same_segment_block {Ω β t : ℝ}
    (hΩ : 0<Ω) (hβ : 0<β) (ht : 0<t) :
    (∫ v in 0..t,∫ u in 0..t,loopGreen Ω β |u-v|) =
      integratedBridgeVariance Ω t +
        integratedEndpointCoefficient Ω t^2*(2*loopGreen Ω β 0+2*loopGreen Ω β t) := by
  let A := integratedEndpointCoefficient Ω t
  let G := loopGreen Ω β
  have hDir (v : ℝ) : Continuous (fun u => bridgePinnedGreen Ω t u v) := by
    unfold bridgePinnedGreen
    fun_prop
  have he (v : ℝ) : Continuous (fun u => bridgeLeft Ω t u*G v+
      bridgeRight Ω t u*G (t-v)) :=
    ((bridgeLeft_continuous Ω t).mul continuous_const).add
      ((bridgeRight_continuous Ω t).mul continuous_const)
  have hi (v : ℝ) : (∫ u in 0..t,G |u-v|) =
      (∫ u in 0..t,bridgePinnedGreen Ω t u v)+A*(G v+G (t-v)) := by
    simp_rw [G,continuous_same_segment_green hΩ hβ ht]
    rw [intervalIntegral.integral_add ((hDir v).intervalIntegrable _ _)
      ((he v).intervalIntegrable _ _),integrate_bridge_interpolate hΩ]
  have hD : Continuous (fun v => ∫ u in 0..t,bridgePinnedGreen Ω t u v) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
    unfold bridgePinnedGreen
    fun_prop
  have hG : Continuous G := rootedLoopGreen_continuous Ω β
  have h1 : Continuous (fun v => G v) := hG
  have h2 : Continuous (fun v => G (t-v)) := hG.comp (continuous_const.sub continuous_id)
  change (∫ v in 0..t,∫ u in 0..t,G |u-v|)=_
  simp_rw [hi]
  have hAdd : IntervalIntegrable (fun v => A*(G v+G (t-v))) volume 0 t :=
    (continuous_const.mul (h1.add h2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hD.intervalIntegrable _ _) hAdd,
    bridge_pinnedGreen_double_integral hΩ ht,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  have hforward : (∫ v in 0..t,G v)=A*(G 0+G t) := by
    simpa only [zero_add,G,A] using
      (integrate_loopGreen_advance (β:=β) hΩ ht 0)
  have hbackward : (∫ v in 0..t,G (t-v))=A*(G t+G 0) := by
    simpa only [sub_self,G,A] using
      (integrate_loopGreen_retreat (β:=β) hΩ ht t)
  rw [hforward,hbackward]
  change _ = integratedBridgeVariance Ω t+A^2*(2*G 0+2*G t)
  unfold G A
  ring

#print axioms physical_green_offdiag_block
#print axioms physical_green_same_segment_block
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKActualContinuousInfluence


noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology

namespace SK.PhysicalRenewal.Mehl
variable {m : ℕ}

theorem actualRootedTime_opposite (d : Fin (m+1)→ℝ) {i j : Fin (m+1)} (h : i≠j) :
    actualRootedTime d i j + actualRootedTime d j i = ∑ q,d q := by
  unfold actualRootedTime
  have hn : i.val≠j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · rw [if_pos hlt.le,if_neg (not_le_of_gt hlt)]
    ring
  · rw [if_neg (not_le_of_gt hgt),if_pos hgt.le]
    ring

private theorem loopGreen_reflect_clock (Ω β t : ℝ) :
    loopGreen Ω β (β-t)=loopGreen Ω β t := by
  unfold loopGreen
  rw [show Ω*(β-t-β/2)=-(Ω*(t-β/2)) by ring,Real.cosh_neg]

theorem actualRootedGreen_symmetric (Ω : ℝ) (d : Fin (m+1)→ℝ) (i j : Fin (m+1)) :
    loopGreen Ω (∑ q,d q) (actualRootedTime d i j)=
      loopGreen Ω (∑ q,d q) (actualRootedTime d j i) := by
  by_cases he : i=j
  · subst j
    rfl
  · have hh := actualRootedTime_opposite d he
    rw [show actualRootedTime d i j=(∑ q,d q)-actualRootedTime d j i by linarith]
    exact loopGreen_reflect_clock _ _ _

theorem actualRootedGreen_step_target (Ω : ℝ) (d : Fin (m+1)→ℝ) (i j : Fin (m+1)) :
    loopGreen Ω (∑ q,d q) (actualRootedTime d i (finRotate (m+1) j)) =
      loopGreen Ω (∑ q,d q) (actualRootedTime d i j+d j) := by
  let R := actualRootedPeriodicClock d i
  by_cases h : finRotate (m+1) j=i
  · rw [h]
    change loopGreen Ω (∑ q,d q) (R.time i)=loopGreen Ω (∑ q,d q) (R.time j+d j)
    rw [R.start,R.seam j h]
    simpa only [sub_zero] using (loopGreen_reflect_clock Ω (∑ q,d q) 0).symm
  · change loopGreen Ω (∑ q,d q) (R.time (finRotate (m+1) j))=
      loopGreen Ω (∑ q,d q) (R.time j+d j)
    rw [R.ordinary j h]

theorem actualRootedTime_step_root (d : Fin (m+1)→ℝ) {i j : Fin (m+1)} (h : i≠j) :
    actualRootedTime d (finRotate (m+1) i) j=actualRootedTime d i j-d i := by
  let R := actualRootedPeriodicClock d j
  have ho := actualRootedTime_opposite d h
  by_cases hs : finRotate (m+1) i=j
  · rw [hs]
    change R.time j=actualRootedTime d i j-d i
    rw [R.start]
    have hS := R.seam i hs
    change actualRootedTime d j i+d i=(∑ q,d q) at hS
    linarith
  · have he := actualRootedTime_opposite d hs
    have hh := R.ordinary i hs
    change actualRootedTime d j (finRotate (m+1) i)=actualRootedTime d j i+d i at hh
    linarith

theorem actualRootedTime_mem_clock (d : Fin (m+1)→ℝ) (hd : ∀ i,0≤d i)
    (i j : Fin (m+1)) : actualRootedTime d i j∈Icc 0 (∑ q,d q) := by
  let p (k : ℕ) : ℝ := ∑ l∈range k, if h : l<m+1 then d ⟨l,h⟩ else 0
  have hmono : Monotone p := by
    intro a b hab
    unfold p
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    intro l _ _
    split_ifs
    · exact hd _
    · exact le_rfl
  have hp0 : p 0=0 := by simp [p]
  have hpb : p (m+1)=∑ q,d q := by unfold p; exact (Finset.sum_fin_eq_sum_range d).symm
  have hL (r : Fin (m+1)) : 0≤p r.val := by rw [←hp0]; exact hmono (Nat.zero_le _)
  have hU (r : Fin (m+1)) : p r.val≤∑ q,d q := by rw [←hpb]; exact hmono r.isLt.le
  change (if i.val≤j.val then p j.val-p i.val else (∑ q,d q)+p j.val-p i.val)
    ∈Icc 0 (∑ q,d q)
  rw [Set.mem_Icc]
  split_ifs with h
  · exact ⟨sub_nonneg.mpr (hmono h),by linarith only [hU j,hL i]⟩
  · exact ⟨by linarith only [hL j,hU i],by linarith only [hmono (Nat.le_of_lt (lt_of_not_ge h))]⟩

theorem actual_disjoint_continuous_root_lift (d : Fin (m+1)→ℝ) (hd : ∀ i,0≤d i)
    {i j : Fin (m+1)} (hij : i≠j) {u v : ℝ}
    (hu : u∈Icc 0 (d i)) (hv : v∈Icc 0 (d j)) :
    actualRootedTime d i j+v-u∈Icc 0 (∑ q,d q) := by
  have hc := (actualRootedTime_mem_clock d hd (finRotate (m+1) i) j).1
  rw [actualRootedTime_step_root d hij] at hc
  refine ⟨by linarith only [hc,hu.2,hv.1],?_⟩
  let R := actualRootedPeriodicClock d i
  by_cases he : finRotate (m+1) j=i
  · have hh := R.seam j he
    change actualRootedTime d i j+d j=(∑ q,d q) at hh
    linarith only [hh,hu.1,hv.2]
  · have hh := R.ordinary j he
    change actualRootedTime d i (finRotate (m+1) j)=actualRootedTime d i j+d j at hh
    have hg := (actualRootedTime_mem_clock d hd i (finRotate (m+1) j)).2
    linarith only [hh,hg,hu.1,hv.2]

/-- The genuine unwrapped covariance block on a fixed circular calendar.
For distinct cells the rooted separation stays on a single lift: it
includes the source cell and excludes the target cell. For the same
cell the circle covariance is taken at its absolute separation. -/
def actualContinuousGreenBlock (Ω : ℝ) (d : Fin (m+1)→ℝ) (i j : Fin (m+1)) : ℝ :=
  if i=j then
    ∫ v in 0..d i,∫ u in 0..d i,loopGreen Ω (∑ q,d q) |u-v|
  else
    ∫ u in 0..d i,∫ v in 0..d j,loopGreen Ω (∑ q,d q) (actualRootedTime d i j+v-u)

theorem actual_continuous_green_block {Ω : ℝ} (hΩ : 0<Ω) (d : Fin (m+1)→ℝ)
    (hd : ∀ j,0<d j) (i j : Fin (m+1)) :
    let G := fun r k => loopGreen Ω (∑ q,d q) (actualRootedTime d r k)
    let e := finRotate (m+1)
    actualContinuousGreenBlock Ω d i j =
      (if i=j then integratedBridgeVariance Ω (d i) else 0)+
      integratedEndpointCoefficient Ω (d i)*integratedEndpointCoefficient Ω (d j)*
        (G i j+G i (e j)+G (e i) j+G (e i) (e j)) := by
  intro G e
  have hβ : 0<∑ q,d q := Finset.sum_pos (fun k _ => hd k) Finset.univ_nonempty
  by_cases hs : i=j
  · subst j
    rw [actualContinuousGreenBlock,if_pos rfl,if_pos rfl,physical_green_same_segment_block hΩ hβ (hd i)]
    have hstart (r : Fin (m+1)) : actualRootedTime d r r=0 := (actualRootedPeriodicClock d r).start
    have hstep : G i (e i)=loopGreen Ω (∑ q,d q) (d i) := by
      unfold G e
      rw [actualRootedGreen_step_target,hstart,zero_add]
    have hsym : G (e i) i=G i (e i) := actualRootedGreen_symmetric Ω d _ _
    rw [hsym,hstep]
    unfold G
    simp_rw [hstart]
    ring
  · rw [actualContinuousGreenBlock,if_neg hs,if_neg hs,physical_green_offdiag_block hΩ (hd i) (hd j)]
    unfold G e
    rw [actualRootedGreen_step_target Ω d i j,
      actualRootedGreen_step_target Ω d (finRotate (m+1) i) j,actualRootedTime_step_root d hs,
      zero_add,show actualRootedTime d i j-d i+d j=actualRootedTime d i j+d j-d i by ring]

/-- The sum of physical continuous force covariance blocks exactly matches
the signed Mehler completion of the square, including the previously
unidentified interval-pinned variance. -/
theorem actual_continuous_influence {Ω : ℝ} (hΩ : 0<Ω)
    (d f : Fin (m+1)→ℝ) (hd : ∀ j,0<d j) :
    (∑ i,∑ j,f i*f j*actualContinuousGreenBlock Ω d i j)/2 =
      calendarPinnedVariance Ω d f+
        (∑ i,actualCalendarEndpointLoad Ω d f i*actualCalendarForceShift Ω d f i)/2 := by
  let ω := fun i => actualCalendarEdgeLoad Ω d f i
  let e := finRotate (m+1)
  let G := fun i j => loopGreen Ω (∑ q,d q) (actualRootedTime d i j)
  have hlin (k : Fin (m+1)→ℝ) :
      (∑ i,(ω i+ω (e.symm i))*k i) = ∑ i,ω i*(k i+k (e i)) := by
    simp only [add_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_equiv e.symm (by simp)
    intro i _
    rw [Equiv.apply_symm_apply]
  have ht (i : Fin (m+1)) :
      actualCalendarForceShift Ω d f i = ∑ j,ω j*(G j i+G (e j) i) := by
    change (∑ j,(ω j+ω (e.symm j))*G j i)=_
    exact hlin _
  have hs (i : Fin (m+1)) (j : Fin (m+1)) : G i j=G j i :=
    actualRootedGreen_symmetric Ω d i j
  have hquad :
      (∑ i,actualCalendarEndpointLoad Ω d f i*actualCalendarForceShift Ω d f i) =
        ∑ i,∑ j,ω i*ω j*(G i j+G i (e j)+G (e i) j+G (e i) (e j)) := by
    change (∑ i,(ω i+ω (e.symm i))*actualCalendarForceShift Ω d f i)=_
    rw [hlin]
    simp_rw [ht,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i,hs (e j) i,hs j (e i),hs (e j) (e i)]
    ring
  have hblocks :
      (∑ i,∑ j,f i*f j*actualContinuousGreenBlock Ω d i j)=
      (∑ i,∑ j,f i*f j*(if i=j then integratedBridgeVariance Ω (d i) else 0))+
      (∑ i,∑ j,f i*f j*(integratedEndpointCoefficient Ω (d i)*integratedEndpointCoefficient Ω (d j)*
        (G i j+G i (e j)+G (e i) j+G (e i) (e j)))) := by
    have H (i j : Fin (m+1)) : f i*f j*actualContinuousGreenBlock Ω d i j =
        f i*f j*(if i=j then integratedBridgeVariance Ω (d i) else 0)+
        f i*f j*(integratedEndpointCoefficient Ω (d i)*integratedEndpointCoefficient Ω (d j)*
          (G i j+G i (e j)+G (e i) j+G (e i) (e j))) := by
      have hh := actual_continuous_green_block hΩ d hd i j
      change actualContinuousGreenBlock Ω d i j =
        (if i=j then integratedBridgeVariance Ω (d i) else 0) +
        integratedEndpointCoefficient Ω (d i)*integratedEndpointCoefficient Ω (d j)*
          (G i j+G i (e j)+G (e i) j+G (e i) (e j)) at hh
      rw [hh,mul_add]
    simp only [H,Finset.sum_add_distrib]
  rw [hblocks,hquad]
  rw [add_div]
  congr 1
  · unfold calendarPinnedVariance
    rw [←Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold ω actualCalendarEdgeLoad integratedEndpointCoefficient
    ring

#print axioms actual_continuous_green_block
#print axioms actual_continuous_influence
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKSpatialCoordinateGram


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

private theorem coherent_pair_translate (Ω z w x : ℝ) :
    coherentTest Ω z x*coherentTest Ω w x =
      Real.exp (Ω*z*w/2)*Real.exp (-Ω*(x-(z+w)/2)^2) := by
  unfold coherentTest
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring

private theorem shifted_gaussian_first {Ω : ℝ} (hΩ : 0<Ω) (a : ℝ) :
    (∫ x, x*Real.exp (-Ω*(x-a)^2)) = a*Real.sqrt (Real.pi/Ω) := by
  let F (x : ℝ) := (x+a)*Real.exp (-Ω*x^2)
  have h := integral_sub_right_eq_self (μ:=volume) F a
  have ht (x : ℝ) : F (x-a)=x*Real.exp (-Ω*(x-a)^2) := by
    dsimp [F]
    rw [sub_add_cancel]
  simp_rw [ht] at h
  rw [h]
  have hs (x : ℝ) : F x=x*Real.exp (-Ω*x^2)+a*Real.exp (-Ω*x^2) := by unfold F; ring
  simp_rw [hs]
  rw [integral_add (integrable_mul_exp_neg_mul_sq hΩ)
     ((integrable_exp_neg_mul_sq hΩ).const_mul a),integral_const_mul,integral_gaussian]
  have hzero : (∫ x : ℝ,x*Real.exp (-Ω*x^2))=0 := by
    have he := (Homeomorph.neg ℝ).isClosedEmbedding.integral_map (μ:=volume)
      (fun x : ℝ => x*Real.exp (-Ω*x^2))
    change (∫ x,x*Real.exp (-Ω*x^2) ∂Measure.map (fun x : ℝ => -x) volume)=
      (∫ x,(-x)*Real.exp (-Ω*(-x)^2)) at he
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at he
    have hodd (x : ℝ) : (-x)*Real.exp (-Ω*(-x)^2)=-(x*Real.exp (-Ω*x^2)) := by
      rw [neg_sq,neg_mul]
    simp_rw [hodd,integral_neg] at he
    linarith
  rw [hzero,zero_add]

theorem coherent_coordinate_gram {Ω : ℝ} (hΩ : 0<Ω) (z w : ℝ) :
    (∫ x,x*(coherentTest Ω z x*coherentTest Ω w x)) =
      ((z+w)/2)*(∫ x,coherentTest Ω z x*coherentTest Ω w x) := by
  simp_rw [coherent_pair_translate,mul_left_comm _ (Real.exp (Ω*z*w/2)),integral_const_mul]
  rw [shifted_gaussian_first hΩ]
  have h := integral_sub_right_eq_self (μ:=volume) (fun x : ℝ => Real.exp (-Ω*x^2)) ((z+w)/2)
  change (∫ x,Real.exp (-Ω*(x-(z+w)/2)^2))=(∫ x,Real.exp (-Ω*x^2)) at h
  rw [h,integral_gaussian]
  ring

/-- The actual spatial oscillator coordinate has the true bare Fock
matrix (z+w)/√(2Ω) on all real coherent test pairs. No factor two or
spin-sign convention is lost. -/
theorem normalized_spatial_coordinate_gram {Ω : ℝ} (hΩ : 0<Ω) (z w : ℝ) :
    (∫ x,x*(singleSpatialTest Ω z x*singleSpatialTest Ω w x)) =
      ((z+w)/Real.sqrt (2*Ω))*Real.exp (z*w) := by
  have hD : Real.sqrt (2*Ω)=2*oscillatorCoordinateScale Ω := by
    unfold oscillatorCoordinateScale
    rw [show 2*Ω=4*(Ω/2) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hS : 0<oscillatorCoordinateScale Ω := Real.sqrt_pos.mpr (by positivity)
  have h := coherent_coordinate_gram hΩ (z/oscillatorCoordinateScale Ω) (w/oscillatorCoordinateScale Ω)
  have hgram : (∫ x,singleSpatialTest Ω z x*singleSpatialTest Ω w x) = Real.exp (z*w) := by
    rw [←normalizedSpatialCoherent_inner Ω hΩ,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [singleSpatial_repr hΩ z,singleSpatial_repr hΩ w] with x hz hw
    rw [Real.inner_apply,hz,hw]
  rw [←hgram]
  unfold singleSpatialTest
  have hC (x : ℝ) : x*((spatialCoherentScale Ω*coherentTest Ω (z/oscillatorCoordinateScale Ω) x)*
        (spatialCoherentScale Ω*coherentTest Ω (w/oscillatorCoordinateScale Ω) x)) =
      (spatialCoherentScale Ω)^2*(x*(coherentTest Ω (z/oscillatorCoordinateScale Ω) x*
        coherentTest Ω (w/oscillatorCoordinateScale Ω) x)) := by ring
  have hC' (x : ℝ) : (spatialCoherentScale Ω*coherentTest Ω (z/oscillatorCoordinateScale Ω) x)*
        (spatialCoherentScale Ω*coherentTest Ω (w/oscillatorCoordinateScale Ω) x) =
      (spatialCoherentScale Ω)^2*(coherentTest Ω (z/oscillatorCoordinateScale Ω) x*
        coherentTest Ω (w/oscillatorCoordinateScale Ω) x) := by ring
  simp_rw [hC,hC',integral_const_mul]
  rw [h,hD]
  field_simp [hS.ne']

#print axioms normalized_spatial_coordinate_gram
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalDuhamelAllVectors


noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

private theorem continuous_eval_family {E F P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
    {D : ℝ→E→L[ℝ] F}
    (hD : ∀ y, Continuous (fun t => D t y))
    (hloc : ∀ t,∃ K : ℝ,∀ᶠ s in 𝓝 t,‖D s‖≤K)
    {r : P→ℝ} (hr : Continuous r) {x : P→E} (hx : Continuous x) :
    Continuous (fun p => D (r p) (x p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK⟩ := hloc (r p)
  exact strong_eval_tendsto (hr.continuousAt.eventually hK)
    (fun y => ((hD y).comp hr).continuousAt) hx.continuousAt

private theorem spectralOrbit_local_bound {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ} (hC : 0≤C) (hl : ∀i,-C≤ell i)
    (t : ℝ) : ∃ M : ℝ,∀ᶠ s in 𝓝 t,‖spectralOrbit b ell hl s‖≤M := by
  refine ⟨Real.exp ((max t 0+1)*C),?_⟩
  have ht : t < max t 0+1 := by have := le_max_left t (0:ℝ); linarith
  filter_upwards [gt_mem_nhds ht] with s hs
  refine (realSpectralHeat_norm_le b ell hl _).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right
    (max_le hs.le (by have := le_max_right t (0:ℝ); linarith)) hC

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The true original Duhamel law extends from the original bath domain to
every literal Fock vector. This is needed at arbitrary bounded observation
insertions; it is not a new trace or observable-identification premise. -/
theorem original_fock_transverse_duhamel_all_vectors {I : Type*} {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i,∃ u : SKFock.bathDomain Ω, (u:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g u=ell i • b i)
    {β : ℝ} (hβ : 0≤β) (x : SKFock.Fock J) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    V β x = D β x + ∫ t in 0..β,D (β-t) (Γ • originalPauliX (V t x)) := by
  let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
  let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
  let B : SKFock.Fock J→L[ℝ] SKFock.Fock J := Γ • originalPauliX
  have hD0 : 0≤physicalElastic Ω g := Finset.sum_nonneg
      (fun j _ => div_nonneg (sq_nonneg _) (hΩ j).le)
  have hV0 := originalEnergyFloor_nonneg hΩ Γ g
  have hV : Continuous (fun p : SKFock.Fock J×ℝ => V p.2 p.1) :=
    continuous_eval_family (spectralOrbit_continuous _ _ hV0 _)
      (spectralOrbit_local_bound _ _ hV0 _) continuous_snd continuous_fst
  have hG : Continuous (fun p : SKFock.Fock J×ℝ => D (β-p.2) (B (V p.2 p.1))) :=
    continuous_eval_family (spectralOrbit_continuous _ _ hD0 _)
      (spectralOrbit_local_bound _ _ hD0 _) (continuous_const.sub continuous_snd)
        (B.continuous.comp hV)
  have hK : Continuous (fun x => ∫ t in 0..β,D (β-t) (B (V t x))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_const
  have hset : IsClosed {x | V β x = D β x + ∫ t in 0..β,D (β-t) (B (V t x))} :=
    isClosed_eq (V β).continuous ((D β).continuous.add hK)
  have hsub : (SKFock.bathDomain Ω : Set (SKFock.Fock J)) ⊆
      {x | V β x = D β x + ∫ t in 0..β,D (β-t) (B (V t x))} := by
    intro y hy
    exact original_fock_transverse_duhamel hΩ Γ g b ell hb hβ ⟨y,hy⟩
  have hU := closure_minimal hsub hset
  rw [(SKFock.bath_domain_dense Ω).closure_eq] at hU
  exact hU (Set.mem_univ x)

#print axioms original_fock_transverse_duhamel_all_vectors
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOrderedMarkedCut


noncomputable section
open Set Filter Finset

namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orderedMarkedWord (D : ℝ→E→L[ℝ] E) (X : ℕ→E→L[ℝ] E) (d : ℕ→ℝ) : ℕ→E→L[ℝ] E
  | 0 => D (d 0)
  | n+1 => (D (d (n+1))).comp ((X (n+1)).comp (orderedMarkedWord D X d n))

private theorem marked_comp_le (A B : E→L[ℝ] E) {a b C : ℝ}
    (hA : ‖A‖≤Real.exp (C*a)) (hB : ‖B‖≤Real.exp (C*b)) :
    ‖A.comp B‖≤Real.exp (C*(a+b)) := by
  refine (A.opNorm_comp_le B).trans (mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le |>.trans_eq ?_)
  rw [←Real.exp_add,mul_add]

private theorem insert_comp_le (A : E→L[ℝ] E) {X : E→L[ℝ] E} (hX : ‖X‖≤1) :
    ‖X.comp A‖≤‖A‖ :=
  (X.opNorm_comp_le A).trans (by simpa using mul_le_mul_of_nonneg_right hX (norm_nonneg A))

theorem orderedMarkedWord_norm_le {D : ℝ→E→L[ℝ] E} {X : ℕ→E→L[ℝ] E} {d : ℕ→ℝ}
    {C : ℝ} (hD : ∀ i,‖D (d i)‖≤Real.exp (C*d i)) (hX : ∀ k,‖X k‖≤1) (n : ℕ) :
    ‖orderedMarkedWord D X d n‖≤Real.exp (C*orderedClockSum d n) := by
  induction n with
  | zero => simpa [orderedMarkedWord,orderedClockSum] using hD 0
  | succ n hn =>
    have h := marked_comp_le (D (d (n+1))) ((X (n+1)).comp (orderedMarkedWord D X d n))
      (hD (n+1)) ((insert_comp_le _ (hX (n+1))).trans hn)
    have hs : orderedClockSum d (n+1) = d (n+1)+orderedClockSum d n := by
      unfold orderedClockSum
      rw [Finset.sum_range_succ d (n+1),add_comm]
    simpa only [orderedMarkedWord,hs] using h

/-- Longest-interval cut for an ordered word with variable, norm-bounded
true insertions. One can now retain two different physical measurement
operators at specific cuts rather than treating them as extra transverse flips. -/
theorem orderedMarkedWord_cut {D : ℝ→E→L[ℝ] E} {X : ℕ→E→L[ℝ] E} {d : ℕ→ℝ}
    {C : ℝ} (hC : 0≤C) (hd : ∀ i,0≤d i) (hD : ∀ i,‖D (d i)‖≤Real.exp (C*d i))
    (hX : ∀ k,‖X k‖≤1) (n k : ℕ) (hk : k≤n) :
    ∃ A B : E→L[ℝ] E,
      orderedMarkedWord D X d n=A.comp ((D (d k)).comp B) ∧
      ‖A‖≤Real.exp (C*orderedClockSum d n) ∧ ‖B‖≤Real.exp (C*orderedClockSum d n) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k=0 := by omega
    subst k
    let I := ContinuousLinearMap.id ℝ E
    have hI : ‖I‖≤Real.exp (C*orderedClockSum d 0) := by
      refine ContinuousLinearMap.norm_id_le.trans ?_
      apply Real.one_le_exp (mul_nonneg hC (Finset.sum_nonneg (fun i _ => hd i)))
    exact ⟨I,I,by simp [orderedMarkedWord,I],hI,hI⟩
  | succ n hn =>
    have hstep : orderedClockSum d (n+1)=orderedClockSum d n+d (n+1) := by
      unfold orderedClockSum
      rw [Finset.sum_range_succ]
    have hmon : Real.exp (C*orderedClockSum d n)≤Real.exp (C*orderedClockSum d (n+1)) := by
      rw [hstep]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hd (n+1))) hC)
    by_cases hlast : k=n+1
    · subst k
      let I := ContinuousLinearMap.id ℝ E
      have hI : ‖I‖≤Real.exp (C*orderedClockSum d (n+1)) := by
        refine ContinuousLinearMap.norm_id_le.trans ?_
        exact Real.one_le_exp (mul_nonneg hC (Finset.sum_nonneg (fun i _ => hd i)))
      refine ⟨I,(X (n+1)).comp (orderedMarkedWord D X d n),by simp [I,orderedMarkedWord],hI,?_⟩
      exact (insert_comp_le _ (hX (n+1))).trans ((orderedMarkedWord_norm_le hD hX n).trans hmon)
    · have hk' : k≤n := by omega
      obtain ⟨A,B,hword,hA,hB⟩ := hn k hk'
      refine ⟨(D (d (n+1))).comp ((X (n+1)).comp A), B, ?_, ?_, hB.trans hmon⟩
      · rw [orderedMarkedWord,hword,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc]
      · have h := marked_comp_le (D (d (n+1))) ((X (n+1)).comp A) (hD (n+1)) ((insert_comp_le _ (hX (n+1))).trans hA)
        rw [hstep,add_comm (orderedClockSum d n) (d (n+1))]
        exact h

#print axioms orderedMarkedWord_norm_le
#print axioms orderedMarkedWord_cut
end SK.PhysicalRenewal.Mehl

-- SOURCE SEGMENT SKOriginalVariableMarkTrace


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Uniform true absolute diagonal bound for the actual original physical
diagonal heat with variable norm-one operators between intervals and a
separate exterior bounded mark. Marks are not counted as transverse flips. -/
theorem actual_original_variable_mark_absolute_diagonal {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (g : J→ℝ) (d : ℕ→{t : ℝ // 0<t}) (n : ℕ)
    (X : ℕ→SKFock.Fock J→L[ℝ] SKFock.Fock J) (hX : ∀ k,‖X k‖≤1)
    (Y : SKFock.Fock J→L[ℝ] SKFock.Fock J) (hY : ‖Y‖≤1)
    {I : Type*} (b : HilbertBasis I ℝ (SKFock.Fock J)) :
    let D := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    (∑' i,ENNReal.ofReal |⟪b i,Y (orderedMarkedWord D X (fun j => d j) n (b i))⟫_ℝ|) ≤
      ENNReal.ofReal
        (originalWordTraceCeiling Ω g (orderedClockSum (fun j => d j) n)*((n:ℝ)+1)^Fintype.card J) := by
  intro D
  let ds (i : ℕ) := (d i:ℝ)
  let β := orderedClockSum ds n
  let c := physicalElastic Ω g
  let f (i : Fin (n+1)) := ds i
  have hf : (∑ i,f i)=β := by
    unfold β orderedClockSum f
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [dif_pos (Finset.mem_range.mp hi)]
  have hβ : 0<β := by
    rw [←hf]
    exact Finset.sum_pos (fun i _ => (d i).property) Finset.univ_nonempty
  obtain ⟨k,_,havg⟩ := some_calendar_longest f
  have hD (i : ℕ) : ‖D (ds i)‖≤Real.exp (c*ds i) := by
    have he : max (ds i) 0=ds i := max_eq_left (d i).property.le
    have hN := realSpectralHeat_norm_le (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) (d i).property.le
    simpa only [D,spectralOrbit,he,c,ds,mul_comm] using hN
  have hc : 0≤c := Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hΩ j).le)
  obtain ⟨A,B,hW,hA,hB⟩ := orderedMarkedWord_cut hc
    (fun i => (d i).property.le) hD hX n k (Nat.lt_succ_iff.mp k.isLt)
  let S := realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    (show 0≤ds k/2 by exact div_nonneg (d k).property.le (by norm_num))
  have hSplit : D (ds k)=(ContinuousLinearMap.adjoint S).comp S := by
    have he : max (ds k) 0=ds k := max_eq_left (d k).property.le
    simpa only [D,spectralOrbit,he,S,ds] using
      realSpectralHeat_half_split (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) (d k).property.le
  have hbk : ds k≤β := by
    rw [←hf]
    exact Finset.single_le_sum (f:=f) (fun i _ => (d i).property.le) (Finset.mem_univ k)
  have hkg : β≤(n+1:ℕ)*ds k := by
    rw [←hf]
    simpa only [Fintype.card_fin] using havg
  have hHS := original_diagonal_halfHS_bound hΩ g hβ (d k).property n hbk hkg b
  have hY' : ‖Y.comp A‖≤‖A‖ :=
    (Y.opNorm_comp_le A).trans (by simpa using mul_le_mul_of_nonneg_right hY (norm_nonneg A))
  have haB : ‖Y.comp A‖^2+‖B‖^2≤2*(Real.exp (c*β))^2 := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hY'.trans hA) 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
    change ‖Y.comp A‖^2≤(Real.exp (c*β))^2 at ha
    change ‖B‖^2≤(Real.exp (c*β))^2 at hb
    linarith only [ha,hb]
  have hpoint (i : I) :
      Y (orderedMarkedWord D X ds n (b i))=(Y.comp A) ((ContinuousLinearMap.adjoint S) (S (B (b i)))) := by
    rw [hW,hSplit]
    rfl
  change (∑' i,ENNReal.ofReal |⟪b i,Y (orderedMarkedWord D X ds n (b i))⟫_ℝ|)≤_
  simp_rw [hpoint]
  have h := (split_trace_absolute b (Y.comp A) S B).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal haB) hHS)
  refine h.trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity : 0≤2*(Real.exp (c*β))^2)]
  unfold originalWordTraceCeiling c β ds
  congr 1
  ring

#print axioms actual_original_variable_mark_absolute_diagonal
end SK.PhysicalRenewal.Mehl
