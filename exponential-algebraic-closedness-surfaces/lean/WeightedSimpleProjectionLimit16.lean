module
public import WeightedPhysicalCountedLimit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
def WeakRead {F:ℝ→Plane→ℂ}{U:Set Plane}(B:(Y:ℝ)→PatchBank (F Y) (regularCurve (F Y) U))
    (D:ℝ→ℝ)(H:Plane→ℝ)(c:ℂ)(χ:Plane→ℝ):Prop:=
  (∀ᶠY:ℝ in atTop,Integrable (fun x=>χ ((B Y).point x)*‖read c ((B Y).vel x)‖^2) (B Y).paramVolume) ∧
  Tendsto (fun Y=>projectedRead (B Y) c χ / D Y) atTop (𝓝 (limitAct H c χ))
theorem reduced_limit {F:ℝ→Plane→ℂ}{U W:Set Plane}(op:IsOpen U)(E:ℝ→Set Plane)
    (B:(Y:ℝ)→PatchBank (F Y) (regularCurve (F Y) U))(D:ℝ→ℝ)(H:Plane→ℝ)(c:ℂ)(χ:Plane→ℝ)
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)(su:tsupport χ⊆U)(sw:tsupport χ⊆W)
    (reg:∀ᶠY:ℝ in atTop,0<D Y ∧ AnalyticOnNhd ℂ (F Y) U ∧ (∀p∈U,¬F Y=ᶠ[𝓝 p]0) ∧(∀p∈U,F Y p=0→p∉E Y→fderiv ℂ (F Y) p≠0))
    (fin:∀ᶠY:ℝ in atTop,countedTest c (F Y) χ≠⊤)
    (cnt:Tendsto (fun Y=>(countedTest c (F Y) χ).toReal / D Y) atTop (𝓝 (limitAct H c χ)))
    (rare:∀u>0,∀ᶠY:ℝ in atTop,pencilMass c (F Y) (W∩E Y)≤ENNReal.ofReal (u*D Y)):
    WeakRead B D H c χ:=by
  obtain ⟨K,bd⟩:=hc.exists_bound_of_continuous sc.continuous
  have cb(p):χ p≤K:= (le_abs_self _).trans (bd p)
  have kp:0≤K:=(nn (0:Plane)).trans (cb _)
  let Δ:=fun Y:ℝ=>(countedTest c (F Y) χ).toReal-projectedRead (B Y) c χ
  have fact(u:ℝ)(up:0<u):∀ᶠY:ℝ in atTop,Integrable (fun x=>χ ((B Y).point x)*‖read c ((B Y).vel x)‖^2) (B Y).paramVolume ∧
      0≤Δ Y/D Y ∧ Δ Y/D Y≤K*u:=by
    filter_upwards [reg,fin,rare u up] with Y rr cf rf
    have loc:=compare_reduced op rr.2.1 rr.2.2.1 (B Y) c χ sc.continuous.measurable nn su sw kp cb (E Y) rr.2.2.2 cf (ne_top_of_le_ne_top ENNReal.ofReal_ne_top rf)
    have sm:=ENNReal.toReal_mono ENNReal.ofReal_ne_top rf
    rw [ENNReal.toReal_ofReal (mul_nonneg up.le rr.1.le)] at sm
    refine ⟨loc.1,div_nonneg loc.2.1 rr.1.le,(div_le_iff₀ rr.1).mpr ?_⟩
    exact loc.2.2.trans ((mul_le_mul_of_nonneg_left sm kp).trans_eq (mul_assoc ..).symm)
  have zero:Tendsto (fun Y=>Δ Y/D Y) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr;intro ε ep
    have pp:0<K+1:=by linarith
    have uv:0<ε/(K+1):=div_pos ep pp
    filter_upwards [fact _ uv] with Y yz
    rw [Real.dist_eq,sub_zero,abs_of_nonneg yz.2.1]
    exact yz.2.2.trans_lt (by rw [←mul_div_assoc,div_lt_iff₀ pp];nlinarith)
  refine ⟨(fact _ zero_lt_one).mono (fun _ h=>h.1),?_⟩
  have sub:=cnt.sub zero
  rw [sub_zero] at sub
  exact sub.congr fun Y=>by dsimp only [Δ];ring
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
