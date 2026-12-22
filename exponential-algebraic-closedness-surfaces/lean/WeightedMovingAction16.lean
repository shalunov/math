module
public import WeightedParametricTail16
public import ECCountTailPayment16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
/-- A capped Poincare-Lelong comparison on the full physical divisor, after division by
the OLD mass and the NEW pitch. The exceptional set may depend on the fixed error, but not
on the old depth chosen to pay it. No convergence of root counts is a hypothesis. -/
theorem moving_action {ι:Type*}{l:Filter ι}{χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)
    {U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)(su:tsupport χ⊆U)(st:tsupport χ⊆T)
    (f g:ι→Plane→ℂ)(H:ι→Plane→ℝ)(hm:∀t,Measurable (H t))(B:∀t,PatchBank (f t) (regularCurve (f t) U))
    (M D:ι→ℝ)(mp:∀ᶠt in l,0<M t)(big:Tendsto D l atTop)
    (hol:∀ᶠt in l,AnalyticOnNhd ℂ (f t) U ∧ AnalyticOnNhd ℂ (g t) U ∧ (∀q∈U,f t q=0→¬f t=ᶠ[𝓝 q]0))
    {b L:ℝ}(bp:0≤b)(lp:0≤L)(tot:∀ᶠt in l,(B t).area T≤ENNReal.ofReal (b*M t))
    (fit:∀ε>0,∀ᶠt in l,∀q∈regularCurve (f t) U∩T,|H t q|≤L ∧ ‖g t q‖≤Real.exp (D t*(H t q+ε)))
    (tail:∀ε>0,∃E:ι→Set Plane,(∀t,MeasurableSet (E t)) ∧
      (∀ᶠt in l,deep (-L*D t) (g t) χ⊆E t ∧
        ∀x∈regularCurve (f t) U∩T,x∉E t→Real.exp (D t*(H t x-ε))≤‖g t x‖) ∧
      ∀u>0,∀ᶠt in l,(B t).area (E t)≤ENNReal.ofReal (u*M t) ∧
        (B t).darg χ (g t) (E t)≤ENNReal.ofReal (u*(M t*D t))):
    Tendsto (fun t=>((2*Real.pi)*(fullTestedMass (f t) (g t) (fun q=>ENNReal.ofReal (χ q))).toReal/D t-
       ∫x,H t ((B t).point x)*curveLevi χ ((B t).point x) ((B t).vel x) ∂(B t).paramVolume)/M t) l (𝓝 0):=by
  obtain ⟨K,kp,raw⟩:=moving_pl_cost
  obtain ⟨k,k0,est⟩:=raw sc hc nn
  have kpos:0≤K:=le_trans zero_le_one kp
  apply Metric.tendsto_nhds.mpr
  intro s sp
  let ε:=min 1 (s/(8*(k*b+1)))
  have ep:0<ε:=lt_min zero_lt_one (by positivity)
  have e1:ε≤1:=min_le_left ..
  have el:ε*(k*b+1)≤s/8:=by apply (le_div_iff₀ (by positivity :0<k*b+1)).mp;rw [div_div];exact min_le_right ..
  let u:=s/(4*(K+(2*L+2)*k+1))
  have hl:0<K+(2*L+2)*k+1:=by positivity
  have up:0<u:=div_pos sp (mul_pos (by norm_num) hl)
  have ul:u*(K+(2*L+2)*k+1)=s/4:=by
    dsimp [u];field_simp [hl.ne'] <;> ring
  obtain ⟨E,em,eb,pay⟩:=tail ε ep
  have inv:Tendsto (fun t=>(D t)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp big
  filter_upwards [hol,tot,fit ε ep,eb,pay u up,mp,big.eventually_gt_atTop 0,inv.eventually (eventually_lt_nhds ep)] with t a bound hi low fee m0 d0 tiny
  let diff:ℝ:=(2*Real.pi)*(fullTestedMass (f t) (g t) (fun q=>ENNReal.ofReal (χ q))).toReal/D t-
      ∫x,H t ((B t).point x)*curveLevi χ ((B t).point x) ((B t).vel x) ∂(B t).paramVolume
  have act:=est op a.1 a.2.1 a.2.2 su (B t) (H t) (hm t) d0 lp ep.le tm (em t) st (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top fee.1) hi low.2
  have rel:|diff|≤K*u*M t+(ε+(D t)⁻¹)*k*(b*M t)+(2*L+ε+(D t)⁻¹)*k*(u*M t):=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    apply act.trans
    have g:=((measure_mono (μ:=(B t).darg χ (g t)) low.1).trans fee.2)
    calc _≤ENNReal.ofReal (D t)⁻¹*(ENNReal.ofReal K*ENNReal.ofReal (u*(M t*D t)))+
       (ENNReal.ofReal ((ε+(D t)⁻¹)*k)*ENNReal.ofReal (b*M t)+ENNReal.ofReal ((2*L+ε+(D t)⁻¹)*k)*ENNReal.ofReal (u*M t)):=by gcongr <;> exact fee.1
         _=_:=by
           rw [show K*u*M t=(D t)⁻¹*(K*(u*(M t*D t))) by field_simp [d0.ne'] <;> ring]
           simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul];ring
  change dist (diff/M t) 0<s
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos m0,div_lt_iff₀ m0]
  apply rel.trans_lt
  calc _≤(K*u+2*ε*(k*b)+(2*L+2)*k*u)*M t:=by
           have e:(D t)⁻¹≤ε:=tiny.le
           calc _=(K*u+(ε+(D t)⁻¹)*(k*b)+(2*L+ε+(D t)⁻¹)*k*u)*M t:=by ring
                _≤_:=by
                  apply mul_le_mul_of_nonneg_right _ m0.le
                  apply add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith : ε+(D t)⁻¹≤2*ε) (mul_nonneg k0 bp)) _)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) k0) up.le
       _<s*M t:=by
          apply mul_lt_mul_of_pos_right _ m0
          nlinarith [el,ul,show 0≤ε from ep.le,show 0≤u from up.le]
end EAC.ResultI.Weighted15.Divisor16
end
