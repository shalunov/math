module
public import WeightedGeometricTail16
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Real
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem pitch_tail_price {ι:Type*}{l:Filter ι}(A D:ι→ℝ){η ξ c j k:ℝ}(ηp:0<η)(ξp:0<ξ)(cp:0<c)
    (small:Tendsto (fun t=>A t/D t) l (𝓝 0))(big:Tendsto D l atTop):
    Tendsto (fun t=>j*((η/D t)/(ξ/A t))+k*(exp (-(c*D t))/(η/D t))) l (𝓝 0):=by
  have e:Tendsto (fun t=>D t*exp (-(c*D t))) l (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_one,neg_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c cp).comp big
  have t₁:=tendsto_const_nhds (x:=j*(η/ξ)) |>.mul small
  have t₂:=tendsto_const_nhds (x:=k/η) |>.mul e
  convert t₁.add t₂ using 1
  · funext t;simp only [Pi.mul_apply,div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  · ring

/-- The old test depth is chosen only after fixing the error tolerance. The target set
and the area and flux on it do not vary with that depth. M need not equal the old pitch A. -/
theorem two_scale_tail {ι Θ:Type*}{l:Filter ι}(A D M:ι→ℝ)(E flux total:ι→ℝ≥0∞)(bad:Θ→ι→ℝ≥0∞)
    {η ξ c:ℝ}(ηp:0<η)(ξp:0<ξ)(cp:0<c)(mp:∀ᶠt in l,0<M t)
    (small:Tendsto (fun t=>A t/D t) l (𝓝 0))(big:Tendsto D l atTop)
    {a j k:ℝ≥0∞}(af:a≠⊤)(jf:j≠⊤)(kf:k≠⊤)
    (totalBd:∃B:ℝ,0≤B∧∀ᶠt in l,total t≤ENNReal.ofReal (B*M t))
    (pay:∀u:ℝ,0<u→∃θ:Θ,∀ᶠt in l,bad θ t≤ENNReal.ofReal (u*M t))
    (bound:∀θ:Θ,∀ᶠt in l,(E t+ENNReal.ofReal (η/D t)*flux t)*ballPay≤a*bad θ t+
      j*ENNReal.ofReal ((η/D t)/(ξ/A t))*total t+k*ENNReal.ofReal (exp (-(c*D t))/(η/D t))*total t)
    (ap:∀ᶠt in l,0≤A t):
    ∀u:ℝ,0<u→∀ᶠt in l,E t≤ENNReal.ofReal (u*M t) ∧flux t≤ENNReal.ofReal (u*(M t*D t)):=by
  intro u up
  obtain ⟨B,bp,all⟩:=totalBd
  let h:=u*min 1 η
  have hp:0<h:=mul_pos up (lt_min zero_lt_one ηp)
  let p:=ballPay.toReal
  have pp:0<p:=ENNReal.toReal_pos ballPay_pos.ne' ballPay_fin
  let s:=h*p/(2*(a.toReal+1))
  have sp:0<s:=by unfold s;positivity
  obtain ⟨θ,old⟩:=pay s sp
  have decay:=pitch_tail_price A D (j:=j.toReal) (k:=k.toReal) ηp ξp cp small big
  have target:0<h*p/(2*(B+1)):=by positivity
  have limit:=decay.eventually (eventually_lt_nhds target)
  filter_upwards [all,old,bound θ,mp,ap,big.eventually_gt_atTop 0,limit] with t tot pr bd mp ap dp tiny
  let q:=(η/D t)/(ξ/A t)
  let v:=exp (-(c*D t))/(η/D t)
  have qn:0≤q:=by unfold q;positivity
  have vn:0≤v:=by unfold v;positivity
  have pEq:ENNReal.ofReal p=ballPay:=ENNReal.ofReal_toReal ballPay_fin
  have one:a.toReal*s≤h*p/2:=by
    have nn:0<a.toReal+1:=by positivity
    calc _≤(a.toReal+1)*s:=by gcongr;linarith
         _=h*p/2:=by unfold s;field_simp <;> ring
  have two:(j.toReal*q+k.toReal*v)*B≤h*p/2:=by
    have cmp:j.toReal*q+k.toReal*v≤h*p/(2*(B+1)):=tiny.le
    calc _≤(h*p/(2*(B+1)))*(B+1):=by gcongr;linarith
         _=h*p/2:=by field_simp <;> ring
  have final:a.toReal*(s*M t)+j.toReal*q*(B*M t)+k.toReal*v*(B*M t)≤h*M t*p:=by
    calc _=(a.toReal*s+(j.toReal*q+k.toReal*v)*B)*M t:=by ring
         _≤(h*p)*M t:=by gcongr;linarith
         _=_:=by ring
  have rr:(E t+ENNReal.ofReal (η/D t)*flux t)*ballPay≤ENNReal.ofReal (h*M t)*ballPay:=by
    apply bd.trans
    calc _≤a*ENNReal.ofReal (s*M t)+j*ENNReal.ofReal q*ENNReal.ofReal (B*M t)+k*ENNReal.ofReal v*ENNReal.ofReal (B*M t):=by gcongr
         _=ENNReal.ofReal (a.toReal*(s*M t)+j.toReal*q*(B*M t)+k.toReal*v*(B*M t)):=by
           simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_toReal af,ENNReal.ofReal_toReal jf,ENNReal.ofReal_toReal kf]
         _≤ENNReal.ofReal (h*M t)*ballPay:=by rw [←pEq,←ENNReal.ofReal_mul (by positivity)];exact ENNReal.ofReal_le_ofReal final
  have rr':=(ENNReal.mul_le_mul_iff_left ballPay_pos.ne' ballPay_fin).mp rr
  have hu:h≤u:=by dsimp [h];nlinarith [min_le_left (1:ℝ) η]
  have hη:h≤u*η:=by dsimp [h];gcongr;exact min_le_right ..
  refine ⟨le_self_add.trans (rr'.trans (ENNReal.ofReal_le_ofReal (by gcongr))),?_⟩
  have pos:0<η/D t:=div_pos ηp dp
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr pos) ENNReal.ofReal_ne_top).mp
  calc _≤E t+ENNReal.ofReal (η/D t)*flux t:=le_add_self
       _≤ENNReal.ofReal (h*M t):=rr'
       _≤ENNReal.ofReal (η/D t)*ENNReal.ofReal (u*(M t*D t)):=by
         rw [←ENNReal.ofReal_mul pos.le];apply ENNReal.ofReal_le_ofReal
         calc _≤u*η*M t:=mul_le_mul_of_nonneg_right hη mp.le
              _=_:=by field_simp
end EAC.ResultI.Weighted15.Divisor16
end
