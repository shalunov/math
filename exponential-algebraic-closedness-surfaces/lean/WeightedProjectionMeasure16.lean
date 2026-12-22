module
public import WeightedActualFirstControl16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.PatchBank
variable {F:Plane→ℂ}{S:Set Plane}
theorem point_measured (B:PatchBank F S):AEMeasurable B.point B.paramVolume:=by
  rw [paramVolume,aemeasurable_sum_measure_iff];intro i
  exact (measurableEmbedding_prodMk_left (β:=ℂ) i).aemeasurable_map_iff.mpr
    (((B.C i).φa.continuousOn.mono inter_subset_left).aemeasurable (B.pm i))
theorem density_transport (B:PatchBank F S)(L:SurfaceDensity)(lm:Measurable (uncurry L)):
    B.densityMeasure L=Measure.map B.point (B.paramVolume.withDensity (fun x=>ENNReal.ofReal (B.readL L x))):=by
  let J:=fun x=>ENNReal.ofReal (B.readL L x)
  have jm:AEMeasurable J B.paramVolume:=ENNReal.measurable_ofReal.comp_aemeasurable (B.meas_physical lm).aemeasurable
  have p:=B.point_measured
  have pm:AEMeasurable B.point (B.paramVolume.withDensity J):=p.mono_ac (withDensity_absolutelyContinuous ..)
  ext T tm
  rw [Measure.map_apply_of_aemeasurable pm tm,withDensity_apply₀ J (p.nullMeasurable tm),←lintegral_indicator₀ (p.nullMeasurable tm),←B.region_action L tm]
  apply lintegral_congr;intro x;by_cases h:B.point x∈T
  · rw [indicator_of_mem h,indicator_of_mem (show x∈B.point ⁻¹' T from h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (show x∉B.point ⁻¹' T from h)]
theorem tested_direction (B:PatchBank F S)(c:ℂ)(g:Plane→ℝ)(gm:Measurable g)(gn:∀x,0≤g x):
    (∫⁻x,ENNReal.ofReal (g x) ∂B.densityMeasure (fun _ v=>‖AffineSlice.read c v‖^2))=
    ∫⁻x,ENNReal.ofReal (g (B.point x)*‖AffineSlice.read c (B.vel x)‖^2) ∂B.paramVolume:=by
  let L:SurfaceDensity:=fun _ v=>‖AffineSlice.read c v‖^2
  have lm:Measurable (uncurry L):=(((readProjection (AffineSlice.shear c)).continuous.comp continuous_snd).norm.pow 2).measurable
  let J:=fun x=>ENNReal.ofReal (B.readL L x)
  let g':=fun x=>ENNReal.ofReal (g x)
  have gm':Measurable g':=ENNReal.measurable_ofReal.comp gm
  have jm:AEMeasurable J B.paramVolume:=ENNReal.measurable_ofReal.comp_aemeasurable (B.meas_physical lm).aemeasurable
  have pm:AEMeasurable B.point (B.paramVolume.withDensity J):=B.point_measured.mono_ac (withDensity_absolutelyContinuous ..)
  rw [B.density_transport L lm]
  change (∫⁻x,g' x ∂Measure.map B.point (B.paramVolume.withDensity J))=_
  rw [lintegral_map' gm'.aemeasurable pm]
  have pe:AEMeasurable (fun x=>g' (B.point x)) B.paramVolume:=gm'.comp_aemeasurable B.point_measured
  rw [lintegral_withDensity_eq_lintegral_mul₀ jm pe]
  apply lintegral_congr;intro x;rw [ENNReal.ofReal_mul (gn _)];change J x * g' (B.point x)=g' (B.point x) * J x;rw [mul_comm] 
end EAC.ResultI.Weighted15.Divisor16.PatchBank
end
