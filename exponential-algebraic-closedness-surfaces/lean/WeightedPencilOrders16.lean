module
public import WeightedPencilArea16
public import StrictFirstAdjustableMass16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Leaf16.First EACJensen16.Raw16
def lineEquiv (e:Frame)(z:ℂ):ℂ≃{p:Plane|equation e z p=0}:=
  { toFun:=fun x=>⟨graph e z x,(go ..).1⟩
    invFun:=fun p=>back e p.val
    left_inv:=fun _=>(go ..).2
    right_inv:=fun p=>Subtype.ext (returns e z p.property) }
theorem pencil_count (e:Frame)(z:ℂ){F:Plane→ℂ}{U:Set Plane}(af:AnalyticOnNhd ℂ F U)(χ:Plane→ℝ≥0∞)(su:support χ⊆U):
    fullTestedMass (equation e z) F χ=∑'s:ℂ,χ (graph e z s)*((analyticOrderAt (F∘graph e z) s).toNat:ℝ≥0∞):=by
  let V:={p:Plane|equation e z p=0}
  let q:=fun p=>χ p*(fullMass (equation e z) F p:ℝ≥0∞)
  have qs:support q⊆V:=by intro p hp;by_contra no;exact hp (by simp [q,fullMass,show ¬Nonempty (FullPointNormalization (equation e z) p) from fun ⟨c⟩=>no c.zero])
  change (∑'p,q p)=_
  rw [←tsum_subtype_eq_of_support_subset qs,←(lineEquiv e z).tsum_eq]
  apply tsum_congr;intro s
  change χ (graph e z s)*_ = _
  by_cases non:χ (graph e z s)=0
  · simp [non]
  · have eq:=full_order e z (af _ (su non)) (go e z s).1
    simpa only [q,lineEquiv,Equiv.coe_fn_mk,eq,(go e z s).2]
theorem area_count {F:Plane→ℂ}{U T:Set Plane}(op:IsOpen U)(af:AnalyticOnNhd ℂ F U)(ac:∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)
    (B:PatchBank F (regularCurve F U))(c:ℂ){K:ℝ}(kp:0<K)
    (bound:∀T:Set Plane,MeasurableSet T→B.area T≤ENNReal.ofReal K*((B.densityMeasure (fun _ v=>‖read c v‖^2)) T+(B.densityMeasure (fun _ v=>‖read (c+1) v‖^2)) T))
    (tm:MeasurableSet T)(tu:T⊆U):
    B.area T≤ENNReal.ofReal K*((∫⁻z,fullTestedMass (equation (shear c) z) F (T.indicator (fun _=>1)))+
      (∫⁻z,fullTestedMass (equation (shear (c+1)) z) F (T.indicator (fun _=>1)))):=by
  let w:=T.indicator (fun _:Plane=>(1:ℝ≥0∞))
  have inc:support w⊆U:= (support_indicator_subset ..).trans tu
  have wme:Measurable w:=measurable_const.indicator tm
  have a(d:ℂ):(B.densityMeasure (fun _ v=>‖read d v‖^2)) T≤(∫⁻z,fullTestedMass (equation (shear d) z) F w):=by
    rw [full_count_projection _ op af inc]
    have h:=(reduced_order_comparison op af ac B (shear d) wme univ (by simp)).1
    unfold w at h; rw [lintegral_indicator tm, setLIntegral_const] at h;simpa only [shear_read,one_mul] using h
  exact (bound T tm).trans (mul_le_mul_right (add_le_add (a c) (a (c+1))) _)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
