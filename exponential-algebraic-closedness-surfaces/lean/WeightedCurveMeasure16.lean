module
public import WeightedChartAction16
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
namespace PatchBank
variable {F:PhysPlane→ℂ}{S:Set PhysPlane}
theorem action_iu (B:PatchBank F S)(L:SurfaceDensity){I:Type}[Countable I](U:I→Set PhysPlane)
    (m:∀j,MeasurableSet (U j))(d:Pairwise (Disjoint on U)):
    B.action L (⋃j,U j)=∑'j,B.action L (U j):=by
  unfold action;rw [ENNReal.tsum_comm]
  apply tsum_congr;intro i
  rw [preimage_iUnion,inter_iUnion]
  have an:ContinuousOn (B.C i).φ (B.piece i):=(B.C i).φa.continuousOn.mono inter_subset_left
  exact lintegral_iUnion (fun j=>meas_part (B.pm i) an (m j)) (fun j k ne=>(Disjoint.preimage (B.C i).φ (d ne)).mono inter_subset_right inter_subset_right) _
def densityMeasure (B:PatchBank F S)(L:SurfaceDensity):Measure PhysPlane:=
  Measure.ofMeasurable (fun s _=>B.action L s) (by simp [action]) (fun {_} m d=>B.action_iu L _ m d)
theorem density_apply (B:PatchBank F S)(L:SurfaceDensity){U:Set PhysPlane}(m:MeasurableSet U):
    B.densityMeasure L U=B.action L U:=by unfold densityMeasure;rw [Measure.ofMeasurable_apply _ m]
theorem density_chart (B:PatchBank F S)(L:SurfaceDensity)(wt:AreaWeight L){φ:ℂ→PhysPlane}{T:Set ℂ}
    (m:MeasurableSet T)(a:AnalyticOnNhd ℂ φ T)(inj:InjOn φ T)(hi:MapsTo φ T S)
    (root:∀z∈T,∀ᶠu in 𝓝 z,F (φ u)=0):
    B.densityMeasure L (φ '' T)=∫⁻z in T,surfaceIntegrand L φ z:=by
  rw [B.density_apply L (m.image_of_continuousOn_injOn a.continuousOn inj),B.chart_action m a inj hi root L wt]
theorem density_atom (B:PatchBank F S)(L:SurfaceDensity)(q:PhysPlane):B.densityMeasure L {q}=0:=by
  rw [B.density_apply L (measurableSet_singleton _),action]
  apply ENNReal.tsum_eq_zero.mpr;intro i
  have incl:B.piece i∩(B.C i).φ ⁻¹' {q}⊆{(B.C i).τ q}:=by
    intro z hz;have read:(B.C i).φ z=q:=hz.2
    exact ((B.C i).reads z hz.1.1).2.symm.trans (congrArg (B.C i).τ read)
  have null:volume (B.piece i∩(B.C i).φ ⁻¹' {q})=0:=measure_mono_null incl (measure_singleton _)
  simp [Measure.restrict_eq_zero.mpr null]
theorem density_on (B:PatchBank F S)(L:SurfaceDensity){U:Set PhysPlane}(m:MeasurableSet U){W:Set PhysPlane}
    (w:MeasurableSet W)(same:U∩S=W∩S):B.densityMeasure L U=B.densityMeasure L W:=by
  rw [B.density_apply _ m,B.density_apply _ w];unfold action;apply tsum_congr;intro i
  suffices sets:B.piece i∩(B.C i).φ ⁻¹' U=B.piece i∩(B.C i).φ ⁻¹' W by rw [sets]
  ext z;apply and_congr_right;intro mem
  have su:B.P i⊆S:=(subset_iUnion B.P i).trans B.total.subset
  have inc:(B.C i).φ z∈S:=su mem.2
  have iff:=Set.ext_iff.mp same ((B.C i).φ z)
  simpa [inc] using iff
end PatchBank
end EAC.ResultI.Weighted15.Divisor16
end
