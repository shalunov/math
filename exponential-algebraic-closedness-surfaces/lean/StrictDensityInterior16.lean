module
public import StrictTranslatedDensity16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16.Density
variable {d n:ℕ}

theorem interior (B:Rate n→L[ℝ]Rate d)(Q:Rate n→L[ℝ]ℝ×ℝ){U:Set (Rate d)}(uo:IsOpen U)
    {τ:(ℝ×ℝ)→ℝ}(tc:Continuous τ)(t0:0<τ 0){κ:Rate n→ℝ}(ki:Integrable κ)(k0:0<κ 0)(kc:ContinuousAt κ 0)(kn:∀u,0≤κ u)
    {m b:ℝ}(mp:0<m)(bn:0≤b)(th:∀y,0≤τ y ∧ τ y≤b){z₀:Rate n}(good:B z₀∈U):
    ∃η h c:ℝ,0<η ∧ 0<h ∧ 0<c ∧ ∀ε,0<ε→ε<η→∀z∈ball z₀ η,‖Q z‖<h*ε→c/ε^2≤coeff B Q U τ κ m ε z:=by
  obtain ⟨a,ap,ba⟩:=Metric.isOpen_iff.mp (uo.preimage B.continuous) z₀ good
  obtain ⟨s,sp,bs⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const tc) 0 (show τ 0/2<τ 0 from by linarith)
  have e1:∀ᶠu in 𝓝 (0:Rate n),κ 0/2<κ u:=kc.tendsto.eventually (Ioi_mem_nhds (by linarith))
  have e2:∀ᶠu in 𝓝 (0:Rate n),‖Q u‖<s/2:=(Q.continuous.norm.continuousAt.eventually_lt_const (by simp;linarith))
  obtain ⟨p,pp,ballp⟩:=Metric.mem_nhds_iff.mp (e1.and e2)
  let v:=min 1 p
  have vp:0<v:=lt_min zero_lt_one pp
  let V:=ball (0:Rate n) v
  have vm:MeasurableSet V:=measurableSet_ball
  have vf:volume V≠⊤:=measure_ball_lt_top.ne
  have va:0<volume.real V:=ENNReal.toReal_pos (measure_ball_pos volume _ vp).ne' vf
  refine ⟨a/3,s/2,volume.real V*(κ 0/2*m*(τ 0/2)),by positivity,by positivity,by positivity,?_⟩
  intro ε ep ea z zb close
  let F:=fun u=>κ u*raw B Q U τ m ε (z-ε • u)
  have fi:Integrable F:=coeff_integrable B Q uo.measurableSet tc.measurable ki mp.le bn th z
  have pos:∀u,0≤F u:=fun u=>mul_nonneg (kn _) (raw_bounds B Q U mp.le bn th _).1
  let q:=(κ 0/2)*(m/ε^2)*(τ 0/2)
  have low:∀u∈V,q≤F u:=by
    intro u hv
    have uv:‖u‖<v:=mem_ball_zero_iff.mp hv
    have u1:=uv.trans_le (min_le_left _ _)
    have hu:=ballp (mem_ball_zero_iff.mpr (uv.trans_le (min_le_right _ _)))
    have hit:B (z-ε • u)∈U:=by
      apply ba;apply mem_ball.mpr
      calc dist (z-ε • u) z₀ ≤ dist (z-ε • u) z+dist z z₀:=dist_triangle ..
           _ < a:=by
             rw [dist_eq_norm (z-ε • u) z,show (z-ε • u)-z=-(ε • u) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
             have le:=mul_lt_mul_of_pos_left u1 ep
             have dz:=mem_ball.mp zb;linarith
    have norm:‖ε⁻¹ • Q z‖<s/2:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),←div_eq_inv_mul];exact (div_lt_iff₀ ep).mpr close
    have val:τ 0/2<τ (ε⁻¹ • Q (z-ε • u)):=by
      apply bs;apply mem_ball_zero_iff.mpr
      rw [map_sub,map_smul,smul_sub,smul_smul,inv_mul_cancel₀ ep.ne',one_smul]
      exact (norm_sub_le ..).trans_lt (by linarith [hu.2])
    change q≤κ u*raw B Q U τ m ε (z-ε • u);rw [raw,if_pos hit]
    dsimp [q];rw [mul_assoc]
    exact mul_le_mul hu.1.le (mul_le_mul_of_nonneg_left val.le (by positivity)) (by positivity) (kn _)
  calc _ = ∫_ in V,q:=by rw [setIntegral_const,smul_eq_mul];dsimp [q];ring
       _ ≤ ∫u in V,F u:=by
          exact setIntegral_mono_on (integrableOn_const vf) fi.integrableOn vm low
       _ ≤ _:=setIntegral_le_integral fi (ae_of_all _ pos)
end EAC.ResultI.StrictCone.Newton16.Density
end
