module
public import WeightedBadDivisorCost16
public import ECCountTailPayment16
@[expose] public section
noncomputable section
set_option maxHeartbeats 450000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem moving_rate {ι:Type*}{l:Filter ι}(A D:ι→ℝ){h ρ:ℝ}(rp:0<ρ)
    (sep:Tendsto (fun t=>A t/D t) l (𝓝 0))(big:Tendsto D l atTop):
    Tendsto (fun t=>D t*(exp (h*A t)*exp (-ρ*D t))) l (𝓝 0):=by
  have q:Tendsto (fun t=>h*(A t/D t)) l (𝓝 0):=by simpa using (tendsto_const_nhds (x:=h)).mul sep
  have decay:Tendsto (fun t=>D t*exp (-(ρ/2)*D t)) l (𝓝 0):=by
    simpa only [comp_def,Real.rpow_one,neg_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ρ/2) (half_pos rp)).comp big
  apply squeeze_zero' _ _ decay
  · filter_upwards [big.eventually_gt_atTop 0] with t dt;positivity
  · filter_upwards [big.eventually_gt_atTop 0,q.eventually (eventually_lt_nhds (half_pos rp))] with t dt qt
    refine mul_le_mul_of_nonneg_left ?_ dt.le;rw [←exp_add]
    apply exp_le_exp.mpr
    rw [←mul_div_assoc] at qt
    have := (div_lt_iff₀ dt).mp qt
    linarith
theorem pay_moving_flux {ι:Type*}{l:Filter ι}(A D M:ι→ℝ)(flux total:ι→ℝ≥0∞)
    {η ρ j h B:ℝ}(ηp:0<η)(rp:0<ρ)(jp:0≤j)(bp:0≤B){K:ℝ≥0∞}(kf:K≠⊤)
    (sep:Tendsto (fun t=>A t/D t) l (𝓝 0))(big:Tendsto D l atTop)(mp:∀ᶠt in l,0<M t)
    (old:∀ᶠt in l,total t≤ENNReal.ofReal (B*M t))
    (geo:∀ᶠt in l,flux t*(ENNReal.ofReal ((η/D t)^2)*ballPay)≤
      K*ENNReal.ofReal (j*exp (h*A t))*ENNReal.ofReal (exp (-ρ*D t))*total t):
    ∀u>0,∀ᶠt in l,flux t≤ENNReal.ofReal (u*(M t*D t)):=by
  intro u up
  let p:=ballPay.toReal;have pp:0<p:=ENNReal.toReal_pos ballPay_pos.ne' ballPay_fin
  have rate:=moving_rate A D (h:=h) rp sep big
  have lim:Tendsto (fun t=>(K.toReal*j*B)*(D t*(exp (h*A t)*exp (-ρ*D t)))) l (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=K.toReal*j*B)).mul rate
  have target:0<u*η^2*p:=by positivity
  filter_upwards [old,geo,mp,big.eventually_gt_atTop 0,lim.eventually (eventually_lt_nhds target)] with t tot gr mm dt small
  let coeff:=((η/D t)^2)*p
  have cf:0<coeff:=by dsimp [coeff];positivity
  have formula:ENNReal.ofReal coeff=ENNReal.ofReal ((η/D t)^2)*ballPay:=by dsimp [coeff,p];rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal ballPay_fin]
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_ne_zero_iff.mpr cf) ENNReal.ofReal_ne_top).mp
  calc _≤K*ENNReal.ofReal (j*exp (h*A t))*ENNReal.ofReal (exp (-ρ*D t))*total t:=by simpa only [formula] using gr
       _≤K*ENNReal.ofReal (j*exp (h*A t))*ENNReal.ofReal (exp (-ρ*D t))*ENNReal.ofReal (B*M t):=mul_le_mul_right tot _
       _=ENNReal.ofReal ((K.toReal*j*exp (h*A t)*exp (-ρ*D t)*B)*M t):=by
          simp (disch:=positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_toReal kf];ring
       _≤ENNReal.ofReal (u*(M t*D t))*ENNReal.ofReal coeff:=by
          rw [←ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [coeff]
          have q:=mul_le_mul_of_nonneg_right small.le (div_nonneg mm.le dt.le)
          convert q using 1 <;> field_simp [dt.ne'] <;> ring
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
