module
public import StrictCoefficientDilation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Density EAC.Tropical
variable {d n:ℕ} {W:Set (Point n)} {L:Layout W d}

theorem Catalogue.coefficient_meas (C:Catalogue L)(i:Occupied C.occ)(Q:Rate n→L[ℝ]ℝ×ℝ)(ε:ℝ):Measurable (C.coefficient i Q ε):=by
  let B:Rate n→L[ℝ]Rate d:=(realRows L.frame).toContinuousLinearMap
  let f:=Density.raw B Q (patch C.walls i.val.1.val) normal.f (C.occ i.val.1 i.val.2) ε
  have h:Measurable f:=raw_meas B Q (patch_open _ _).measurableSet normal.smooth.continuous.measurable _ _
  have a:Continuous (fun x:Rate n×Rate n=>x.1-ε • x.2):=continuous_fst.sub (continuous_snd.const_smul ε)
  have hm:Measurable (fun x:Rate n×Rate n=>(standard n).f x.2*f (x.1-ε • x.2)):=((standard n).smooth.continuous.measurable.comp measurable_snd).mul (h.comp a.measurable)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
end EAC.ResultI.StrictCone.Newton16
end
