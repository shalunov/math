module
public import ECCountUnmaskedObstruction16
public import StrictFastLeviPositive16
public import WeightedReducedMaskRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Metric Real Function MeasureTheory
open scoped Classical ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
variable {F:Plane→ℂ}{S T:Set Plane}
def act (B:PatchBank F S)(H χ:Plane→ℝ):ℝ:=∫x,H (B.point x)*curveLevi χ (B.point x) (B.vel x) ∂B.paramVolume
def readFn (B:PatchBank F S)(c:ℂ)(χ:Plane→ℝ)(x:PatchBank.ParamSpace):ℝ:=χ (B.point x)*‖read c (B.vel x)‖^2
theorem smooth_action (B:PatchBank F S)(c:ℂ)(χ Q:Plane→ℝ)
    (hi:∀j,Integrable (readFn B (steps c j) (fun z=>Q z*coeff c χ z j)) B.paramVolume):
    Integrable (fun x=>Q (B.point x)*curveLevi χ (B.point x) (B.vel x)) B.paramVolume ∧
    act B Q χ=∑j:Fin 4,projectedRead B (steps c j) (fun z=>Q z*coeff c χ z j):=by
  have eq(x:PatchBank.ParamSpace):Q (B.point x)*curveLevi χ (B.point x) (B.vel x)=∑j,readFn B (steps c j) (fun z=>Q z*coeff c χ z j) x:=by
    rw [read_levis c χ (B.point x) (B.vel x),Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;unfold readFn;ring
  constructor
  · simp_rw [eq];exact integrable_finsetSum _ (fun j _=>hi j)
  · unfold act; simp_rw [eq];rw [integral_finsetSum _ (fun j _=>hi j)];rfl
theorem action_error (B:PatchBank F S)(χ H Q:Plane→ℝ)(sc:ContDiff ℝ 2 χ)
    (tm:MeasurableSet T)(su:tsupport χ⊆T)(hm:ContinuousOn H T)(qm:Continuous Q)
    {k d z:ℝ}(kp:0≤k)(dp:0≤d)(zp:0≤z)(lev:∀p v,|curveLevi χ p v|≤k*‖v‖^2)
    (dif:∀p∈T,|H p-Q p|≤d)(area:B.area T≤ENNReal.ofReal z)
    (qi:Integrable (fun x=>Q (B.point x)*curveLevi χ (B.point x) (B.vel x)) B.paramVolume):
    |act B H χ-act B Q χ|≤d*k*z:=by
  let J:=fun x:PatchBank.ParamSpace=>(H (B.point x)-Q (B.point x))*curveLevi χ (B.point x) (B.vel x)
  have bd:=B.excess_bound (E:=∅) MeasurableSet.empty tm su kp dp dp lev H Q (fun p pm _=>dif p pm.2) (fun p pm=>dif p pm.2)
  simp only [measure_empty,mul_zero,add_zero] at bd
  have bound:(∫⁻x,‖J x‖ₑ ∂B.paramVolume)≤ENNReal.ofReal (d*k*z):=by
    rw [ENNReal.ofReal_mul (mul_nonneg dp kp)]
    simpa only [J,Real.enorm_eq_ofReal_abs] using bd.trans (mul_le_mul_right area _)
  let h':Plane→ℝ:=T.piecewise (fun x=>H x-Q x) 0
  have mh:Measurable h':=(hm.sub qm.continuousOn).measurable_piecewise continuousOn_const tm
  have hj:AEStronglyMeasurable J B.paramVolume:=by
    have old:=B.meas_physical (L:=fun p v=>h' p*curveLevi χ p v) ((mh.comp measurable_fst).mul (levi_meas sc))
    apply old.congr;apply ae_of_all;intro x;by_cases m:B.point x∈T
    · change h' (B.point x)*_=J x;rw [show h' (B.point x)=H (B.point x)-Q (B.point x) from piecewise_eq_of_mem T _ _ m]
    · change h' (B.point x)*_=J x;simp [J,levi_off (fun z=>m (su z))]
  have ji:Integrable J B.paramVolume:=⟨hj,hasFiniteIntegral_iff_enorm.mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  have eq:act B H χ=(∫x,J x ∂B.paramVolume)+act B Q χ:=by
    unfold act;rw [←integral_add ji qi];apply integral_congr_ae;apply ae_of_all;intro x;unfold J;ring
  rw [eq,add_sub_cancel_right]
  have raw:=enorm_integral_le_lintegral_enorm (μ:=B.paramVolume) J
  rw [Real.enorm_eq_ofReal_abs] at raw
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg dp kp) zp)).mp (raw.trans bound)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
