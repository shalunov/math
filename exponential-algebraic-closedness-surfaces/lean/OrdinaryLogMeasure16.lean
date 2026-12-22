module
public import OrdinaryLogMean16
public import WeightedVagueLimit15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported Interval
namespace EAC.ResultI.StrictCone.Newton16
variable {n:ℕ}
theorem scalar_log_limit (U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop)(F:ℝ→ℝ)(cf:Continuous F)
    (M:ℝ)(bound:∀t,|F t|≤M):
    ∃l:ℝ,Tendsto (fun k:ℕ=>logMean F (k+1)) U (𝓝 l) ∧
      ∀s:ℝ,Tendsto (fun k:ℕ=>logMean (fun t=>F (t+s)) (k+1)) U (𝓝 l):=by
  have mean (k:ℕ):‖logMean F (k+1)‖≤M:=by
    have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=F) (a:=0) (b:=(k:ℝ)+1) (C:=M) (fun s _=>by simpa using bound s)
    rw [logMean,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have kp:0<(k:ℝ)+1:=by positivity
    rw [←div_eq_inv_mul];apply (div_le_iff₀ kp).mpr
    simpa [abs_of_pos kp] using b
  have mem:Metric.closedBall (0:ℝ) M∈U.map (fun k:ℕ=>logMean F (k+1)):=by
    change ∀ᶠk:ℕ in (U:Filter ℕ),logMean F ((k:ℝ)+1)∈closedBall 0 M
    exact Eventually.of_forall (fun k=>by simpa only [mem_closedBall,dist_zero_right] using mean k)
  obtain ⟨l,_,lim⟩:=(isCompact_closedBall (0:ℝ) M).ultrafilter_le_nhds' _ mem
  refine ⟨l,lim,fun s=>?_⟩
  have up:Tendsto (fun k:ℕ=>(k:ℝ)+1) (U:Filter ℕ) atTop:=
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left late
  have z:=(logMean_shift_tendsto F cf.intervalIntegrable s M (fun t _=>bound t)).comp up
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using z.add lim
/-- One homogeneous candidate for all test functions without any assumption
of uniqueness of a raw-width cluster. The same ultrafilter works for any
additional components; translating log-scales leaves every test unchanged. -/
theorem log_vague_measure (U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop)(p:ℝ→(C_c(Vec n,ℝ)→ₚ[ℝ]ℝ))
    (cont:∀g,Continuous (fun t=>p t g))(bound:∀g,∃M:ℝ,∀t,|p t g|≤M):
    ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧ ∀g:C_c(Vec n,ℝ),∀s:ℝ,
    Tendsto (fun k:ℕ=>logMean (fun u=>p (u+s) g) (k+1)) U (𝓝 (∫x,g x ∂ν)):=by
  have lim (g:C_c(Vec n,ℝ)):∃l:ℝ,Tendsto (fun k:ℕ=>logMean (fun t=>p t g) (k+1)) U (𝓝 l) ∧ ∀s:ℝ,Tendsto (fun k:ℕ=>logMean (fun t=>p (t+s) g) (k+1)) U (𝓝 l):=by
    obtain ⟨M,b⟩:=bound g
    exact scalar_log_limit U late _ (cont g) M b
  choose l hl using lim
  have pos (k:ℕ):0≤(k:ℝ)+1:=by positivity
  let P:C_c(Vec n,ℝ)→ₚ[ℝ]ℝ:={
    toFun:=l
    map_add':=by
      intro f g;apply tendsto_nhds_unique (hl (f+g)).1
      apply ((hl f).1.add (hl g).1).congr;intro k
      change logMean _ _+logMean _ _=logMean _ _
      unfold logMean;simp only [map_add];rw [intervalIntegral.integral_add ((cont f).intervalIntegrable ..) ((cont g).intervalIntegrable ..),mul_add]
    map_smul':=by
      intro c f;apply tendsto_nhds_unique (hl (c • f)).1
      apply ((hl f).1.const_mul c).congr;intro k;unfold logMean;simp only [map_smul,smul_eq_mul,RingHom.id_apply,intervalIntegral.integral_const_mul];ring
    monotone':=by
      intro f g h;apply le_of_tendsto_of_tendsto' (hl f).1 (hl g).1;intro k;unfold logMean
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (pos k) ((cont f).intervalIntegrable ..) ((cont g).intervalIntegrable ..) (fun t _=>(p t).monotone h)) (by positivity)}
  refine ⟨RealRMK.rieszMeasure P,inferInstance,inferInstance,fun g s=>?_⟩
  rw [RealRMK.integral_rieszMeasure];exact (hl g).2 s
end EAC.ResultI.StrictCone.Newton16
end
