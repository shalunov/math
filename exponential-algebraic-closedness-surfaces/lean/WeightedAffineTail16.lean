module
public import WeightedSlicedFees16
@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
/-- Integrate the finite uniform physical price over all affine levels BEFORE taking the old
and new scale limits. No equicontinuity, measurable choice of atlases, or a bound on the
worst slice of the old exceptional locus is required. -/
theorem full_tail {ι Θ:Type*}{l:Filter ι}(e:Frame){U W:Set Plane}(op:IsOpen U)(wm:MeasurableSet W)
    (wc:IsCompact W)(B:∀z,PatchBank (equation e z) (regularCurve (equation e z) U))
    (G:ι→Plane→ℂ){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(A D:ι→ℝ)(E:ι→Set Plane)(bad:Θ→ι→Set Plane)
    (em:∀ᶠt in l,MeasurableSet (E t))(bm:∀θ,∀ᶠt in l,MeasurableSet (bad θ t))
    (ag:∀ᶠt in l,∀q∈tsupport χ,AnalyticAt ℂ (G t) q)
    {η ξ ρ:ℝ}(ηp:0<η)(ξp:0<ξ)(rp:0<ρ)(sep:Tendsto (fun t=>A t/D t) l (𝓝 0))(big:Tendsto D l atTop)(ap:∀ᶠt in l,0≤A t)
    {a j k:ℝ≥0∞}(af:a≠⊤)(jf:j≠⊤)(kf:k≠⊤)
    (old:∀u>0,∃θ:Θ,∀ᶠt in l, volume (U∩bad θ t)≤ENNReal.ofReal u)
    (geo:∀θ:Θ,∀ᶠt in l,∀z:ℂ,((B z).area (E t)+ENNReal.ofReal (η/D t)*(B z).darg χ (G t) (E t))*ballPay ≤
      a*(B z).area (bad θ t)+j*ENNReal.ofReal ((η/D t)/(ξ/A t))*(B z).area W+
      k*ENNReal.ofReal (Real.exp (-(ρ*D t))/(η/D t))*(B z).area W):
    ∀u>0,∀ᶠt in l,(∫⁻z,(B z).area (E t))≤ENNReal.ofReal u ∧
      (∫⁻z,(B z).darg χ (G t) (E t))≤ENNReal.ofReal (u*D t):=by
  let J:=ENNReal.ofReal (‖e (0,1)‖^2)*ENNReal.ofReal |LinearMap.det ((e.restrictScalars ℝ).symm:Plane→ₗ[ℝ]Plane)|
  have fin:J≠⊤:=by dsimp [J];finiteness
  obtain ⟨mw,eqw⟩:=integrated_area e op wm B
  let total:=∫⁻z,(B z).area W
  have tf:total≠⊤:=by
    change (∫⁻z,(B z).area W)≠⊤;rw [eqw]
    have f:volume (U∩W)≠⊤:=ne_top_of_le_ne_top wc.measure_lt_top.ne (measure_mono inter_subset_right)
    exact ENNReal.mul_ne_top fin f
  let v:=fun t=>∫⁻z,(B z).area (E t)
  let g:=fun t=>∫⁻z,(B z).darg χ (G t) (E t)
  let o:=fun θ t=>∫⁻z,(B z).area (bad θ t)
  have sm:∀u>0,∃θ:Θ,∀ᶠt in l,o θ t≤ENNReal.ofReal (u*1):=by
    intro u up;let h:=u/(J.toReal+1);have hp:0<h:=by dsimp [h];positivity
    obtain ⟨θ,mask⟩:=old h hp
    refine ⟨θ,?_⟩;filter_upwards [mask,bm θ] with t mass meas
    have eqa: o θ t=J*volume (U∩bad θ t):=(integrated_area e op meas B).2
    rw [eqa,mul_one]
    calc _≤J*ENNReal.ofReal h:=mul_le_mul_right mass _
         _=ENNReal.ofReal (J.toReal*h):=by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal fin]
         _≤_:=by apply ENNReal.ofReal_le_ofReal;calc
                   _≤(J.toReal+1)*h:=by gcongr;linarith
                   _=u:=by dsimp [h];field_simp
  have upper:∃b:ℝ,0≤b∧∀ᶠt in l,total≤ENNReal.ofReal (b*1):=⟨total.toReal,ENNReal.toReal_nonneg,.of_forall fun _=>by simp [ENNReal.ofReal_toReal tf]⟩
  have pay(θ:Θ):∀ᶠt in l,(v t+ENNReal.ofReal (η/D t)*g t)*ballPay≤a*o θ t+
      j*ENNReal.ofReal ((η/D t)/(ξ/A t))*total+k*ENNReal.ofReal (Real.exp (-(ρ*D t))/(η/D t))*total:=by
    filter_upwards [geo θ,em,bm θ,ag] with t cost me mb hg
    exact total_fee (integrated_area e op me B).1 (integrated_darg e op me B sc hg).1
      (integrated_area e op mb B).1 mw ENNReal.ofReal_ne_top af (ENNReal.mul_ne_top jf ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top kf ENNReal.ofReal_ne_top) ballPay_fin cost
  simpa only [one_mul,mul_one,v,g] using (two_scale_tail A D (fun _=>1) v g (fun _=>total) o ηp ξp rp (.of_forall fun _=>zero_lt_one) sep big af jf kf upper sm pay ap)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
