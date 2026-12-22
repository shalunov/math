module
public import WeightedPhysicalCoarea16
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def sliceAction (L:Plane→L[ℂ]ℂ)(S:Set Plane)(χ:Plane→ℝ≥0∞)(z:ℂ):ℝ≥0∞:=
    ∫⁻p in S∩L ⁻¹' {z},χ p ∂Measure.count
theorem sliceAction_indicator (L:Plane→L[ℂ]ℂ){S T:Set Plane}(ms:MeasurableSet S)(mt:MeasurableSet T)(c:ℝ≥0∞):
    sliceAction L S (T.indicator (fun _=>c))=fun z=>c*sliced L (S∩T) z:=by
  funext z;rw [sliceAction,lintegral_indicator mt,lintegral_const,Measure.restrict_apply_univ,Measure.restrict_apply mt,
    Measure.count_apply (mt.inter (ms.inter (L.continuous.measurable (measurableSet_singleton _))))]
  rw [show T∩(S∩L ⁻¹' {z})=(S∩T)∩L ⁻¹' {z} by ext p;simp [and_assoc,and_comm,and_left_comm]]
theorem tested_coarea {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(L:Plane→L[ℂ]ℂ){χ:Plane→ℝ≥0∞}(mc:Measurable χ):
    AEMeasurable (sliceAction L S χ) volume ∧
      (∫⁻x,χ x ∂B.densityMeasure (fun _ v=>‖L v‖^2))=∫⁻z,sliceAction L S χ z:=by
  let μ:=B.densityMeasure (fun _ v=>‖L v‖^2)
  have ms:MeasurableSet S:=B.total ▸ MeasurableSet.iUnion B.measurable
  refine Measurable.ennreal_induction (motive:=fun χ=>AEMeasurable (sliceAction L S χ) volume ∧ (∫⁻x,χ x ∂μ)=∫⁻z,sliceAction L S χ z) ?_ ?_ ?_ mc
  · intro c T mt
    obtain ⟨m,e⟩:=physical_coarea B L mt
    rw [sliceAction_indicator L ms mt c]
    exact ⟨aemeasurable_const.mul m,by rw [lintegral_indicator mt,lintegral_const,Measure.restrict_apply_univ,lintegral_const_mul'' c m,e]⟩
  · intro χ ψ _ c p hc hp
    have read:sliceAction L S (χ+ψ)=sliceAction L S χ+sliceAction L S ψ:=funext fun z=>lintegral_add_left c ψ
    rw [read];exact ⟨hc.1.add hp.1,by rw [Pi.add_def,lintegral_add_left c,hc.2,hp.2,Pi.add_def,lintegral_add_left' hc.1]⟩
  · intro u m mono ih
    have read:sliceAction L S (fun x=>⨆k,u k x)=fun z=>⨆k,sliceAction L S (u k) z:=funext fun z=>lintegral_iSup m mono
    have inc:Monotone (fun k=>sliceAction L S (u k)):=fun i j le z=>lintegral_mono (mono le)
    rw [read];exact ⟨.iSup (fun k=>(ih k).1),by rw [lintegral_iSup m mono,lintegral_iSup' (fun k=>(ih k).1) (ae_of_all _ (fun z i j le=>inc le z))];exact iSup_congr (fun k=>(ih k).2)⟩
end EAC.ResultI.Weighted15.Divisor16
end
