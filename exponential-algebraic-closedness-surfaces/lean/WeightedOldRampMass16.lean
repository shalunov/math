module
public import WeightedNearGreen16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
namespace DepthCut
theorem ramp_mass {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p):
    ∃k:ℝ,0≤k ∧∀{F g:Plane→ℂ}{U:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ g U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→tsupport χ⊆U→∀B:PatchBank F (regularCurve F U),
    ∀{T E:Set Plane},MeasurableSet T→MeasurableSet E→tsupport χ⊆T→∀{c:ℝ},0<c→∀d val dl dr:ℝ,0≤dl→0≤dr→
    (∀p∈regularCurve F U∩T,p∉E→|logRamp c d (g p)-val|≤dl)→(∀p∈regularCurve F U∩T,|logRamp c d (g p)-val|≤dr)→
    (∫⁻x,ENNReal.ofReal (χ (B.point x)*curveLevi (logRamp c d∘g) (B.point x) (B.vel x)) ∂B.paramVolume)≤
      ENNReal.ofReal (dl*k)*B.area T+ENNReal.ofReal (dr*k)*B.area E:=by
  obtain ⟨k,kp,bb⟩:=spatial_levi_bound sc hc;refine ⟨k,kp,?_⟩
  intro F g U op an ag active ss B T E tm em st c cp d val dl dr dp rp near far
  let u:=logRamp c d∘g
  have sm(p)(pu:p∈U):ContDiffAt ℝ 2 u p:=((smooth_logRamp cp d).of_le (by decide)).contDiffAt.comp p (((ag p pu).contDiffAt (n:=2)).restrict_scalars ℝ)
  have G:=green_near op an active B sc hc ss sm
  have C:=global_green op an active B sc hc ss (contDiff_const (c:=val))
  have z(v q:Plane):curveLevi (fun _:Plane=>val) q v=0:=by simp [curveLevi]
  have hzero:(∫x,B.readL (pairLevi (fun _=>val) χ) x ∂B.paramVolume)=0:=by rw [C.2.2];simp [PatchBank.readL,pairLevi,z]
  let P:=B.readL (pairLevi u χ)-B.readL (pairLevi (fun _=>val) χ)
  have ip:Integrable P B.paramVolume:=G.1.sub C.1
  have eq:(∫x,B.readL (pairLevi χ u) x ∂B.paramVolume)=∫x,P x ∂B.paramVolume:=by
    rw [←G.2.2,show (∫x,P x ∂B.paramVolume)=_ from integral_sub G.1 C.1,hzero,sub_zero]
  have pos:0≤ᵐ[B.paramVolume]B.readL (pairLevi χ u):=by
    filter_upwards [B.volume_mem] with x xm
    have inc:B.P x.1⊆regularCurve F U:=(subset_iUnion B.P x.1).trans B.total.subset
    exact mul_nonneg (nn _) (positive_spatial_ramp (ag _ (inc xm.2).1) cp d _)
  change (∫⁻x,ENNReal.ofReal (B.readL (pairLevi χ u) x) ∂B.paramVolume)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal G.2.1 pos,eq]
  calc ENNReal.ofReal (∫x,P x ∂B.paramVolume)≤ENNReal.ofReal (∫x,|P x| ∂B.paramVolume):=ENNReal.ofReal_le_ofReal (integral_mono ip ip.abs fun _=>le_abs_self _)
       _=∫⁻x,ENNReal.ofReal |(u (B.point x)-val)*curveLevi χ (B.point x) (B.vel x)| ∂B.paramVolume:=by
          rw [ofReal_integral_eq_lintegral_ofReal ip.abs (ae_of_all _ fun _=>abs_nonneg _)];apply lintegral_congr;intro x
          change ENNReal.ofReal |u (B.point x)*_ - val*_|=_;rw [sub_mul]
       _≤_:=B.excess_bound em tm st kp dp rp bb u (fun _=>val) near far
theorem log_bounds {x:ℂ}{c d m h:ℝ}(cp:0<c)(dm:0≤m)(dh:0≤h)(dd:0≤d)(ceil:‖x‖≤Real.exp h):
    |logRamp c d x-ramp d|≤d+c*h ∧(Real.exp (-m)≤‖x‖→|logRamp c d x-ramp d|≤c*max m h):=by
  have r0:ramp 0=0:=ramp_low le_rfl
  have rd:0≤ramp d:=by rw [ramp];exact intervalIntegral.integral_nonneg dd (fun _ _=>Real.smoothTransition.nonneg _)
  have ub:ramp d≤d:=by have m:=ramp_lip 0 d;simpa [r0,abs_of_nonneg rd,abs_of_nonneg dd] using m
  by_cases nz:x=0
  · simp only [nz,logRamp,ite_true,zero_sub,abs_neg,abs_of_nonneg rd,norm_zero,not_le.mpr (Real.exp_pos _),false_implies,and_true]
    linarith [mul_nonneg cp.le dh]
  · have pos:=norm_pos_iff.mpr nz;have up:Real.log ‖x‖≤h:=(Real.log_le_iff_le_exp pos).mpr ceil
    have lip:=ramp_lip d (c*Real.log ‖x‖+d)
    simp only [logRamp,if_neg nz,add_sub_cancel_right,abs_mul,abs_of_pos cp] at lip ⊢
    constructor
    · by_cases above:0≤c*Real.log ‖x‖+d
      · have ll:-(d+c*h)≤ c*Real.log ‖x‖:=by linarith [mul_nonneg cp.le dh]
        apply lip.trans;rw [show c*|Real.log ‖x‖|=|c*Real.log ‖x‖| by rw [abs_mul,abs_of_pos cp],abs_le];exact ⟨ll,by linarith [mul_le_mul_of_nonneg_left up cp.le]⟩
      · rw [ramp_low (le_of_not_ge above),zero_sub,abs_neg,abs_of_nonneg rd];linarith [mul_nonneg cp.le dh]
    · intro low;have lb: -m≤Real.log ‖x‖:=(Real.le_log_iff_exp_le pos).mpr low
      apply lip.trans;apply mul_le_mul_of_nonneg_left _ cp.le
      rw [abs_le];exact ⟨(neg_le_neg (le_max_left _ _)).trans lb,up.trans (le_max_right _ _)⟩
end DepthCut
end EAC.ResultI.Weighted15.Divisor16
end
