module
public import WeightedAffineCurrentRead16
public import WeightedSmallBadCut16
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open DepthCut
abbrev PencilBank (e:Frame)(U:Set Plane):=∀z:ℂ,PatchBank (equation e z) (regularCurve (equation e z) U)
def totArea (e:Frame){U:Set Plane}(B:PencilBank e U)(T:Set Plane):ℝ≥0∞:=∫⁻z,(B z).area T
theorem pencil_gate_price {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p):
    ∃k:ℝ,0≤k ∧∀(e:Frame){U T:Set Plane},IsOpen U→MeasurableSet T→tsupport χ⊆U→tsupport χ⊆T→
    ∀(B:PencilBank e U)(g:Plane→ℂ),AnalyticOnNhd ℂ g U→∀{c d m h:ℝ},0<c→0≤d→0≤m→0≤h→
    (∀p∈U∩T,‖g p‖≤Real.exp h)→∀sq:Bool,
    let gain:=2*(2*d+c*h)+1
    (∫⁻z,curvature (B z) χ (DepthCut.potential g c d sq))≤
      ENNReal.ofReal (gain*(c*max m h)*k)*totArea e B T+ENNReal.ofReal (gain*(d+c*h)*k)*totArea e B (T∩depthRegion U g (Real.exp (-m))):=by
  obtain ⟨k,kn,est⟩:=gate_potential_cost sc hc nn
  refine ⟨k,kn,?_⟩
  intro e U T op tm su st B g ag c d m h cp dp mp hp ceil sq gain
  let E:=T∩depthRegion U g (Real.exp (-m))
  have em:MeasurableSet E:=tm.inter (depthRegion_meas op ag.continuousOn _)
  let a:=ENNReal.ofReal (gain*(c*max m h)*k);let b:=ENNReal.ofReal (gain*(d+c*h)*k)
  calc _≤∫⁻z,a*(B z).area T+b*(B z).area E:=by
          apply lintegral_mono;intro z
          exact est op (fun p _=>analytic e z p) ag (fun p _ _=>aff_non e z p) su (B z) tm em st cp dp mp hp
            (fun p pm=>ceil p ⟨pm.1.1,pm.2⟩) (fun p pm notm=>le_of_not_ge (fun le=>notm ⟨pm.2,pm.1.1,le⟩)) sq
       _=_:=by
          rw [lintegral_add_left (f:=fun z=>a*(B z).area T) (measurable_const.mul (integrated_area e op tm B).1),lintegral_const_mul' _ _ (show a≠⊤ from ENNReal.ofReal_ne_top),lintegral_const_mul' _ _ (show b≠⊤ from ENNReal.ofReal_ne_top)];rfl
theorem pencil_gate_small {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)
    (e:Frame){U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)(su:tsupport χ⊆U)(st:tsupport χ⊆T)
    (B:PencilBank e U)(g:Plane→ℂ)(ag:AnalyticOnNhd ℂ g U){h:ℝ}(hp:0≤h)(hi:∀p∈U∩T,‖g p‖≤Real.exp h)
    (finite:totArea e B T≠⊤)(small:∀u>0,∃m:ℝ,0≤m∧totArea e B (T∩depthRegion U g (Real.exp (-m)))≤ENNReal.ofReal u):
    ∀ε>0,∀ᶠc:ℝ in 𝓝[>]0,∀d∈Icc (0:ℝ) 4,∀sq:Bool,
      (∫⁻z,curvature (B z) χ (DepthCut.potential g c d sq))≤ENNReal.ofReal ε:=by
  obtain ⟨k,kp,est⟩:=pencil_gate_price sc hc nn
  intro ε ep
  let K:=2*(8+h)+1;have Kp:0<K:=by dsimp [K];linarith
  let b:=K*(4+h)*k+1;have bp:0<b:=by dsimp [b];positivity
  obtain ⟨m,mp,sm⟩:=small (ε/(2*b)) (by positivity)
  let v:=(totArea e B T).toReal;have vp:0≤v:=ENNReal.toReal_nonneg
  let a:=K*(max m h)*k*v+1
  have mx:0≤max m h:=mp.trans (le_max_left ..)
  have ap:0<a:=by dsimp [a];positivity
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity:0<ε/(2*a)))] with c cp c₁ ca
  have cpos:0<c:=cp
  have hc':c*h≤h:=by exact le_trans (mul_le_mul_of_nonneg_right (show c≤1 from (show c<1 from c₁).le) hp) (by simp)
  have ma:c*a≤ε/2:=by have z:=(lt_div_iff₀ (show 0<2*a by positivity)).mp (show c<ε/(2*a) from ca);linarith
  intro d hd sq
  let gd:=2*(2*d+c*h)+1
  have gp:0≤gd:=by dsimp [gd];nlinarith [hd.1,mul_nonneg cpos.le hp]
  have gu:gd≤K:=by dsimp [gd,K];linarith [hd.2]
  have vd:0≤d+c*h:=add_nonneg hd.1 (mul_nonneg cpos.le hp)
  have ub:gd*(d+c*h)*k*(ε/(2*b))≤ε/2:=by
    have u:gd*(d+c*h)*k≤b:=by
      calc _≤K*(4+h)*k:=by gcongr <;> first | exact hd.2 | exact hc' | exact gu
           _≤_:=by dsimp [b];linarith
    calc _≤b*(ε/(2*b)):=mul_le_mul_of_nonneg_right u (by positivity)
         _=_:=by field_simp <;>ring
  have ua:gd*(c*max m h)*k*v≤ε/2:=by
    calc _≤K*(c*max m h)*k*v:=by gcongr
         _≤c*a:=by dsimp [a];nlinarith
         _≤_:=ma
  have bd:=est e op tm su st B g ag cpos hd.1 mp hp hi sq
  refine bd.trans ((add_le_add le_rfl (mul_le_mul_right sm _)).trans ?_)
  change ENNReal.ofReal (gd*(c*max m h)*k)*totArea e B T+ENNReal.ofReal (gd*(d+c*h)*k)*_≤_
  rw [←ENNReal.ofReal_toReal finite,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal;linarith
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
