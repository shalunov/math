module
public import WeightedMeanFlux16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def probeBase:ContDiffBump (0:Plane):=⟨1/2,1,by norm_num,by norm_num⟩
def probe (p:Plane)(r:ℝ)(v:Plane):ℝ:=probeBase (r⁻¹ • (v-p))
theorem probe_smooth (p:Plane)(r:ℝ):ContDiff ℝ 2 (probe p r):=by
  change ContDiff ℝ 2 ((probeBase:Plane→ℝ) ∘ (fun v:Plane=>r⁻¹ • (v-p)))
  exact
  probeBase.contDiff.comp ((contDiff_id (𝕜:=ℝ) (E:=Plane)).sub (contDiff_const (c:=p)) |>.const_smul (r⁻¹))
theorem probe_center (p:Plane)(r:ℝ):probe p r p=1:=by simp only [probe,sub_self,smul_zero];exact probeBase.one_of_mem_closedBall (mem_closedBall_self probeBase.rIn_pos.le)
theorem probe_nn (p v:Plane)(r:ℝ):0≤probe p r v:=probeBase.nonneg
theorem probe_low {p v:Plane}{r:ℝ}(rp:0<r)(low:‖v-p‖<r/2):
    probe p r =ᶠ[𝓝 v] (fun _=>1):=by
  have cf:ContinuousAt (fun u:Plane=>r⁻¹ • (u-p)) v:=(continuousAt_id.sub (continuousAt_const (y:=p))).const_smul (r⁻¹)
  apply (probeBase.eventuallyEq_one_of_mem_ball (x:=r⁻¹ • (v-p)) _).comp_tendsto cf
  change dist (r⁻¹ • (v-p)) 0<(1/2:ℝ)
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,←div_eq_inv_mul,div_lt_iff₀ rp];linarith
theorem probe_high {p v:Plane}{r:ℝ}(rp:0<r)(high:r<‖v-p‖):probe p r =ᶠ[𝓝 v] (fun _=>0):=by
  have ed:∀ᶠu in 𝓝 v,r<‖u-p‖:=(continuousAt_const.eventually_lt (continuousAt_id.sub continuousAt_const).norm high)
  filter_upwards [ed] with u gu
  apply probeBase.zero_of_le_dist
  change (1:ℝ)≤dist (r⁻¹ • (u-p)) 0
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,←div_eq_inv_mul,one_le_div rp];exact gu.le
theorem probe_derivative:
    ∃C:ℝ,0<C ∧ ∀(p v:Plane)(r:ℝ),0<r→‖fderiv ℝ (probe p r) v‖≤C/r:=by
  have bd: BddAbove (range (fun x:Plane=>‖fderiv ℝ (probeBase:Plane→ℝ) x‖)) :=
    ((probeBase.contDiff (n:=1)).continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport ((probeBase.hasCompactSupport.fderiv ℝ).norm)
  obtain ⟨B,bb⟩:=bd
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  intro p v r rp
  let L:=r⁻¹ • (1:Plane→L[ℝ]Plane)
  have ad:HasFDerivAt (fun u:Plane=>r⁻¹ • (u-p)) L v:=((hasFDerivAt_id (𝕜:=ℝ) v).sub_const p).const_smul (r⁻¹)
  have eq:=((probeBase.contDiff (n:=1)).differentiable one_ne_zero (r⁻¹ • (v-p))).hasFDerivAt.comp v ad
  rw [show fderiv ℝ (probe p r) v=_ from eq.fderiv]
  calc
    _≤‖fderiv ℝ (probeBase:Plane→ℝ) (r⁻¹ • (v-p))‖*‖L‖:=ContinuousLinearMap.opNorm_comp_le .. 
    _≤max B 1*‖L‖:=mul_le_mul_of_nonneg_right ((bb (Set.mem_range_self _)).trans (le_max_left ..)) (norm_nonneg _)
    _=_:=by simp [L,norm_smul,Real.norm_eq_abs,abs_of_pos rp,div_eq_mul_inv]
end EAC.ResultI.Weighted15.Divisor16
end
