module
public import WeightedCurveMeasure16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
namespace PatchBank
variable {F:PhysPlane→ℂ}{S:Set PhysPlane}
abbrev ParamSpace:=ℕ × ℂ
def paramVolume (B:PatchBank F S):Measure ParamSpace:=
  Measure.sum (fun i:ℕ=>Measure.map (Prod.mk i) (volume.restrict (B.piece i)))
def point (B:PatchBank F S)(x:ParamSpace):PhysPlane:=(B.C x.1).φ x.2
def vel (B:PatchBank F S)(x:ParamSpace):PhysPlane:=deriv (B.C x.1).φ x.2
def readL (B:PatchBank F S)(L:SurfaceDensity)(x:ParamSpace):ℝ:=L (B.point x) (B.vel x)
theorem volume_lintegral (B:PatchBank F S)(f:ParamSpace→ℝ≥0∞):
    (∫⁻x,f x ∂B.paramVolume)=∑'i,∫⁻z in B.piece i,f (i,z):=by
  rw [paramVolume,lintegral_sum_measure];apply tsum_congr;intro i
  exact (measurableEmbedding_prodMk_left (β:=ℂ) i).lintegral_map _
theorem volume_ae (B:PatchBank F S){P:ParamSpace→Prop}
    (h:∀i,∀ᵐz ∂volume.restrict (B.piece i),P (i,z)):∀ᵐx ∂B.paramVolume,P x:=by
  rw [paramVolume,Measure.ae_sum_iff]
  intro i;exact (measurableEmbedding_prodMk_left (β:=ℂ) i).ae_map_iff.mpr (h i)
theorem volume_mem (B:PatchBank F S):∀ᵐx ∂B.paramVolume,x.2∈B.piece x.1:=B.volume_ae fun i=>self_mem_ae_restrict (B.pm i)
theorem read_measurable (B:PatchBank F S)(L:SurfaceDensity)
    (h:∀i,AEMeasurable (fun z=>L ((B.C i).φ z) (deriv (B.C i).φ z)) (volume.restrict (B.piece i))):
    AEStronglyMeasurable (B.readL L) B.paramVolume:=by
  apply AEMeasurable.aestronglyMeasurable
  rw [paramVolume,aemeasurable_sum_measure_iff];intro i
  exact (measurableEmbedding_prodMk_left (β:=ℂ) i).aemeasurable_map_iff.mpr (h i)
theorem total_action (B:PatchBank F S)(L:SurfaceDensity):
    (∫⁻x,ENNReal.ofReal (B.readL L x) ∂B.paramVolume)=B.densityMeasure L univ:=by
  rw [B.volume_lintegral,B.density_apply L MeasurableSet.univ,action];simp only [preimage_univ,inter_univ];rfl
theorem volume_int (B:PatchBank F S)(L:SurfaceDensity)(int:Integrable (B.readL L) B.paramVolume):
    (∫x,B.readL L x ∂B.paramVolume)=(B.densityMeasure L univ).toReal-
      (B.densityMeasure (fun q v=>-L q v) univ).toReal:=by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part int,←B.total_action,←B.total_action];rfl
theorem int_of_compact_support (B:PatchBank F S){L:SurfaceDensity}
    (meas:AEStronglyMeasurable (B.readL L) B.paramVolume)
    (cost:B.densityMeasure (fun q v=>|L q v|) univ<⊤):Integrable (B.readL L) B.paramVolume:=by
  refine ⟨meas,?_⟩
  rw [←B.total_action] at cost
  simpa only [hasFiniteIntegral_iff_enorm,Real.enorm_eq_ofReal_abs,readL] using cost
end PatchBank
end EAC.ResultI.Weighted15.Divisor16
end
