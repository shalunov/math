module
public import WeightedHolomorphicStrip15
public import Mathlib.MeasureTheory.Integral.MeanInequalities
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

theorem countable_cauchy {I:Type} [Countable I] {X:Type*} [MeasurableSpace X] (μ:I→Measure X) (u v:I→X→ℝ≥0∞)
    (um:∀i,AEMeasurable (u i) (μ i)) (vm:∀i,AEMeasurable (v i) (μ i)):
    (∑'i,∫⁻x,u i x*v i x ∂μ i)≤
      (∑'i,∫⁻x,(u i x)^2 ∂μ i)^(1/2:ℝ)*(∑'i,∫⁻x,(v i x)^2 ∂μ i)^(1/2:ℝ):=by
  letI : MeasurableSpace I:=⊤
  haveI : MeasurableSingletonClass I:=⟨fun _=>trivial⟩
  let σ:=Measure.sum (fun i=>(μ i).map (Prod.mk i))
  let U:I×X→ℝ≥0∞:=fun z=>u z.1 z.2
  let V:I×X→ℝ≥0∞:=fun z=>v z.1 z.2
  have aux (g:I×X→ℝ≥0∞):(∫⁻z,g z ∂σ)=∑'i,∫⁻x,g (i,x) ∂μ i:=by
    rw [show (∫⁻z,g z ∂σ)=_ from lintegral_sum_measure ..]
    exact tsum_congr fun i=>(measurableEmbedding_prodMk_left i).lintegral_map g
  have mU:AEMeasurable U σ:=aemeasurable_sum_measure_iff.mpr fun i=>(measurableEmbedding_prodMk_left i).aemeasurable_map_iff.mpr (um i)
  have mV:AEMeasurable V σ:=aemeasurable_sum_measure_iff.mpr fun i=>(measurableEmbedding_prodMk_left i).aemeasurable_map_iff.mpr (vm i)
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq σ Real.HolderConjugate.two_two mU mV
  simpa only [aux,U,V,Pi.mul_apply,ENNReal.rpow_two] using h

end EAC.ResultI.Weighted15
end
