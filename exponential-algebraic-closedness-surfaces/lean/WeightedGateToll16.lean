module
public import WeightedSmallGate16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
def asGate (c:ℝ)(g:Plane→ℂ)(x:Plane):ℝ:=logRamp c 4 (g x)-logRamp c 3 (g x)
theorem gate_values {c:ℝ}(hc:0<c)(g:Plane→ℂ)(x:Plane):0≤asGate c g x∧asGate c g x≤1 ∧
    (‖g x‖≤Real.exp (-4/c)→asGate c g x=0)∧(Real.exp (-2/c)≤‖g x‖→asGate c g x=1):=by
  by_cases h:g x=0
  · simp [asGate,logRamp,h,not_le_of_gt (Real.exp_pos (-2/c))]
  let y:=c*Real.log ‖g x‖+4
  have eq:asGate c g x=gate y:=by unfold asGate logRamp gate y;simp only [if_neg h];congr 2;ring
  rw [eq];refine ⟨(gate_bounds _).1,(gate_bounds _).2,?_,?_⟩
  · intro low;apply gate_low;have a:=(Real.log_le_iff_le_exp (norm_pos_iff.mpr h)).mpr low
    have b:=(le_div_iff₀ hc).mp a;dsimp [y];linarith [mul_comm c (Real.log ‖g x‖)]
  · intro hi;apply gate_high;have a:=(Real.le_log_iff_exp_le (norm_pos_iff.mpr h)).mpr hi
    have b:=(div_le_iff₀ hc).mp a;dsimp [y];linarith [mul_comm c (Real.log ‖g x‖)]
def toll {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(χ:Plane→ℝ)(L:SurfaceDensity):ℝ≥0∞:=
  ∫⁻x,ENNReal.ofReal (χ (B.point x)*B.readL L x) ∂B.paramVolume
theorem gate_toll {f g:Plane→ℂ}{U:Set Plane}(op:IsOpen U)(af:AnalyticOnNhd ℂ f U)(ag:AnalyticOnNhd ℂ g U)
    (act:∀q∈U,f q=0→¬f=ᶠ[𝓝 q]0)(B:PatchBank f (regularCurve f U)){χ:Plane→ℝ}
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(sub:tsupport χ⊆U)(nn:∀q,0≤χ q){c:ℝ}(cp:0<c):
    let u:=asGate c g
    toll B χ (fun q v=>|curveLevi u q v|)≤curvature B χ (potential g c 4 false)+curvature B χ (potential g c 3 false) ∧
    toll B χ (formEnergy u)≤curvature B χ (potential g c 4 true)+curvature B χ (potential g c 3 true):=by
  intro u
  have meas (d:ℝ)(s:Bool):AEMeasurable (fun x=>ENNReal.ofReal (χ (B.point x)*curveLevi (potential g c d s) (B.point x) (B.vel x))) B.paramVolume:=by
    have sm(p)(pu:p∈U):ContDiffAt ℝ 2 (logRamp c d∘g) p:=((smooth_logRamp cp d).of_le (by decide)).contDiffAt.comp p (((ag p pu).contDiffAt (n:=2)).restrict_scalars ℝ)
    have co(p)(pu:p∈U):ContDiffAt ℝ 2 (potential g c d s) p:=by cases s <;> first | exact sm p pu | exact (sm p pu).pow 2
    exact ENNReal.measurable_ofReal.comp_aemeasurable (green_near op af act B sc hc sub co).2.1.aestronglyMeasurable.aemeasurable
  have cmp(s:Bool)(L:SurfaceDensity)(h:∀q∈regularCurve f U,∀v,L q v≤curveLevi (potential g c 4 s) q v+curveLevi (potential g c 3 s) q v):
      toll B χ L≤curvature B χ (potential g c 4 s)+curvature B χ (potential g c 3 s):=by
    unfold toll curvature;rw [←lintegral_add_left' (meas 4 s)]
    apply lintegral_mono_ae;filter_upwards [B.volume_mem] with x xm
    have inc:B.P x.1⊆regularCurve f U:=(subset_iUnion B.P x.1).trans B.total.subset
    have b:=mul_le_mul_of_nonneg_left (h _ (inc xm.2) (B.vel x)) (nn (B.point x))
    rw [mul_add] at b;exact (ENNReal.ofReal_le_ofReal b).trans ENNReal.ofReal_add_le
  constructor
  · apply cmp false;intro q qm v;have b:=(gate_costs (ag q qm.1) cp 4 v).1;rw [show (4:ℝ)-1=3 by norm_num] at b;exact b
  · apply cmp true;intro q qm v;have b:=(gate_costs (ag q qm.1) cp 4 v).2;rw [show (4:ℝ)-1=3 by norm_num] at b;exact b
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
