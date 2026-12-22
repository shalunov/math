module
public import WeightedDivisorCircular16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Real
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
def taperedCount (f:ℂ→ℂ)(c:ℂ)(a b R:ℝ):ℝ:=∑z∈bank f c R,(orderAt f c R z:ℝ)*taper c a b z
def radialPair (u:ℂ→ℝ)(c:ℂ)(a b:ℝ):ℝ:=(circleAverage u c (exp b)-circleAverage u c (exp a))/(b-a)
/-- An L¹ potential error on the enlarged chart controls the actual divisor
pairing, integrated over *all* test centers. No circle-by-circle convergence
or regular-value condition on the zeros is assumed. -/
theorem local_weak_error {f:ℂ→ℂ}{h:ℂ→ℝ}{S U:Set ℂ}(ms:MeasurableSet S)
    {a b R N:ℝ}(ab:a<b)(rb:exp b≤R)(near:∀c∈S,closedBall c R⊆U)
    (an:AnalyticOnNhd ℂ f U)(ch:ContinuousOn h U)
    (e:ℂ→ℝ)(em:Measurable e)(ei:Integrable e)(value:∀z∈U,e z=N*log ‖f z‖-h z):
    ∫ c in S,|N*taperedCount f c a b R-radialPair h c a b| ≤
      (2/(b-a))*(∫z:ℂ,|e z|):=by
  have ap(c)(hc:c∈S):N*taperedCount f c a b R-radialPair h c a b=radialPair e c a b:=by
    have cir (r:ℝ)(rp:0<r)(hR:r≤R):circleAverage e c r=N*circleAverage (fun z=>log ‖f z‖) c r-circleAverage h c r:=by
      have inside:sphere c |r|⊆U:=(show sphere c |r|⊆closedBall c R from (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by simpa only [abs_of_pos rp] using hR)))).trans (near c hc)
      have li:=((an.mono inside).meromorphicOn).circleIntegrable_log_norm
      have hi:CircleIntegrable h c r:=ContinuousOn.circleIntegrable rp.le (ch.mono (by simpa only [abs_of_pos rp] using inside))
      have ni:CircleIntegrable (fun z=>N*log ‖f z‖) c r:=li.const_mul N
      calc
        _=circleAverage (fun z=>N*log ‖f z‖-h z) c r:=circleAverage_congr_sphere (fun z hz=>value z (inside hz))
        _=N*circleAverage (fun z=>log ‖f z‖) c r-circleAverage h c r:=by
          change circleAverage ((fun z=>N*log ‖f z‖)-h) c r=_
          rw [circleAverage_sub ni hi]
          congr 1;exact circleAverage_fun_smul (a:=N) (f:=fun z=>log ‖f z‖) (c:=c) (R:=r)
    rw [taperedCount,local_divisor_taper ab rb (an.mono (near c hc))]
    rw [radialPair,radialPair,cir _ (exp_pos b) rb,cir _ (exp_pos a) ((exp_le_exp.mpr ab.le).trans rb)]
    ring
  have A:=circular_L1 (exp a) e em ei;have B:=circular_L1 (exp b) e em ei
  have inte:Integrable (fun c=>radialPair e c a b):=(B.1.sub A.1).div_const _
  have major:=B.1.abs.add A.1.abs
  calc
    _=∫c in S,|radialPair e c a b|:=setIntegral_congr_fun ms (fun c hc=>congrArg abs (ap c hc))
    _≤∫c:ℂ,|radialPair e c a b|:=integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun c=>abs_nonneg _)) inte.abs
    _≤∫c:ℂ,(|circleAverage e c (exp b)|+|circleAverage e c (exp a)|)/(b-a):=by
      apply integral_mono inte.abs (major.div_const _);intro c
      change |(circleAverage e c (exp b)-circleAverage e c (exp a))/(b-a)|≤_
      rw [abs_div,abs_of_pos (sub_pos.mpr ab)]
      exact div_le_div_of_nonneg_right (abs_sub _ _) (sub_nonneg.mpr ab.le)
    _≤_:=by
      rw [integral_div,integral_add B.1.abs A.1.abs]
      have v:=add_le_add B.2 A.2
      simp only [Real.norm_eq_abs] at v
      calc
        _≤_:=div_le_div_of_nonneg_right v (sub_nonneg.mpr ab.le)
        _=_:=by ring
end EAC.ResultI.Weighted15.Divisor16
end
