module
public import WeightedAffineSlice16
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem integrated_area (e:Frame){U E:Set Plane}(op:IsOpen U)(em:MeasurableSet E)
    (B:∀z:ℂ,PatchBank (equation e z) (regularCurve (equation e z) U)):
    let factor:=ENNReal.ofReal (‖e (0,1)‖^2)*ENNReal.ofReal |LinearMap.det ((e.restrictScalars ℝ).symm:Plane→ₗ[ℝ]Plane)|
    Measurable (fun z=>(B z).area E) ∧(∫⁻z,(B z).area E)=factor*volume (U∩E):=by
  intro factor
  have eq: (fun z=>(B z).area E)=fun z=>ENNReal.ofReal (‖e (0,1)‖^2)*volume (Prod.mk z ⁻¹' (e ⁻¹' (U∩E))):=by funext z;exact slice_area e z op em (B z)
  have m:=e.continuous.measurable (op.measurableSet.inter em)
  rw [eq];refine ⟨measurable_const.mul (measurable_measure_prodMk_left m),?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←Measure.prod_apply m,←Measure.volume_eq_prod]
  letI : (volume:Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have vol:= (volume:Measure Plane).addHaar_preimage_continuousLinearEquiv (e.restrictScalars ℝ) (U∩E)
  change ENNReal.ofReal (‖e (0,1)‖^2)*volume ((e.restrictScalars ℝ) ⁻¹' (U∩E))=_
  rw [vol];ring
theorem tested_count (e:Frame)(z:ℂ){U:Set Plane}(op:IsOpen U){G:Plane→ℂ}(ag:AnalyticOnNhd ℂ G U)
    {χ:Plane→ℝ≥0∞}(ss:support χ⊆U):
    fullTestedMass (equation e z) G χ=sliceAction (readProjection e) {p∈U|G p=0}
      (fun p=>χ p*(cutOrder G e p:ℝ≥0∞)) z:=by
  let Z:={p∈U|G p=0}∩readProjection e ⁻¹' {z}
  have gm:Measurable (U.indicator G):=ag.continuousOn.measurable_piecewise continuousOn_const op.measurableSet
  have ee:{p∈U|G p=0}=U∩(U.indicator G) ⁻¹' {0}:=by ext p;apply and_congr_right;intro m;simp [m]
  have mz:MeasurableSet Z:=by unfold Z;rw [ee];exact (op.measurableSet.inter (gm (measurableSet_singleton _))).inter ((readProjection e).measurable (measurableSet_singleton _))
  unfold sliceAction fullTestedMass
  change (∑'p,χ p*(fullMass (equation e z) G p:ℝ≥0∞))=∫⁻p in Z,χ p*(cutOrder G e p:ℝ≥0∞) ∂Measure.count
  rw [←lintegral_indicator mz,lintegral_count]
  apply tsum_congr;intro p
  by_cases cp:χ p=0
  · simp [cp,indicator]
  have pu:=ss (show p∈support χ from cp)
  by_cases eq:equation e z p=0
  · have q: (e.symm p).1=z:=sub_eq_zero.mp eq
    have read:fullMass (equation e z) G p=cutOrder G e p:=by rw [full_order e z (ag p pu) eq];simp [cutOrder,graph,back,comp_def,q]
    rw [read]
    by_cases gz:G p=0
    · rw [indicator_of_mem (show p∈Z from ⟨⟨pu,gz⟩,q⟩)]
    · rw [indicator_of_notMem (show p∉Z from fun h=>gz h.1.2)]
      have ao:AnalyticAt ℂ (G∘graph e z) (back e p):=(ag p pu).comp_of_eq (ana_graph ..) (returns e z eq)
      have az:analyticOrderAt (G∘graph e z) (back e p)=0:=ao.analyticOrderAt_eq_zero.mpr (by simpa [comp_def,returns e z eq] using gz)
      have order:cutOrder G e p=0:=by simpa [cutOrder,graph,back,comp_def,q] using congrArg ENat.toNat az
      simp [order]
  · rw [indicator_of_notMem (show p∉Z from fun m=>eq (sub_eq_zero.mpr m.2))]
    have no:¬Nonempty (FullPointNormalization (equation e z) p):=fun ⟨A⟩=>eq A.zero
    simp [fullMass,no]
theorem full_count_projection (e:Frame){U:Set Plane}(op:IsOpen U){G:Plane→ℂ}(ag:AnalyticOnNhd ℂ G U)
    {χ:Plane→ℝ≥0∞}(ss:support χ⊆U):
    (∫⁻z,fullTestedMass (equation e z) G χ)=projectedTotal G e U χ:=
  lintegral_congr (fun z=>tested_count e z op ag ss)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
