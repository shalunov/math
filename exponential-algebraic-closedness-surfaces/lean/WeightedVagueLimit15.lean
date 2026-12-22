module
public import WeightedSingularStokes15
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15
variable {X I:Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A common fixed ultrafilter extracts all current components simultaneously.
Only local mass bounds enter; no global finite mass/tightness is assumed. -/
theorem vague_ultralimit (U:Ultrafilter I) (μ:I→Measure X)
    (localBound:∀K:Set X,IsCompact K→∃C:ℝ≥0∞,C≠⊤ ∧ ∀i,μ i K≤C):
    ∃ν:Measure X,ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀f:C_c(X,ℝ),Tendsto (fun i=>∫x,f x ∂μ i) U (𝓝 (∫x,f x ∂ν)):=by
  letI inst (i:I):IsFiniteMeasureOnCompacts (μ i):=⟨fun {K} kc=>by
    obtain ⟨C,ct,b⟩:=localBound K kc;exact (b i).trans_lt ct.lt_top⟩
  let L:=fun i=>integralPositiveLinearMap (μ i)
  have conv (f:C_c(X,ℝ)):∃l:ℝ,Tendsto (fun i=>L i f) U (𝓝 l):=by
    let K:=tsupport (f:X→ℝ)
    have kc:IsCompact K:=f.hasCompactSupport
    obtain ⟨C,ct,b⟩:=localBound K kc
    obtain ⟨M,bm⟩:=kc.exists_bound_of_continuousOn f.continuous.continuousOn
    let R:=max 0 M*C.toReal
    have bd (i):‖L i f‖≤R:=by
      have eq:(∫x in K,f x ∂μ i)=∫x,f x ∂μ i:=setIntegral_eq_integral_of_forall_compl_eq_zero fun x nx=>image_eq_zero_of_notMem_tsupport nx
      change ‖∫x,f x ∂μ i‖≤R
      rw [←eq]
      refine (norm_setIntegral_le_of_norm_le_const (kc.measure_lt_top) (C:=max 0 M) (fun x hx=>(bm _ hx).trans (le_max_right ..))).trans ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ct (b i)) (le_max_left ..)
    have mem:Metric.closedBall (0:ℝ) R ∈U.map (fun i=>L i f):=by
      change ∀ᶠ i in (U:Filter I),L i f∈Metric.closedBall (0:ℝ) R
      apply Filter.Eventually.of_forall;intro i
      simpa [Metric.mem_closedBall,dist_zero_right] using bd i
    obtain ⟨z,_,lim⟩:=(isCompact_closedBall (0:ℝ) R).ultrafilter_le_nhds' (U.map (fun i=>L i f)) mem
    exact ⟨z,lim⟩
  choose l hl using conv
  let P:C_c(X,ℝ)→ₚ[ℝ]ℝ:={
    toFun:=l
    map_add':=fun f g=>tendsto_nhds_unique (hl (f+g)) (by simpa only [map_add] using (hl f).add (hl g))
    map_smul':=fun c f=>tendsto_nhds_unique (hl (c • f)) (by simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using (hl f).const_mul c)
    monotone':=fun f g h=>le_of_tendsto_of_tendsto' (hl f) (hl g) (fun i=>(L i).monotone h)}
  refine ⟨RealRMK.rieszMeasure P,inferInstance,inferInstance,fun f=>?_⟩
  rw [RealRMK.integral_rieszMeasure];exact hl f
end EAC.ResultI.Weighted15
end
