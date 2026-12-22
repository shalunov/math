module
public import ECCountGrassmann16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {p d:ℕ}
theorem moving_rank_drops {M:ℕ→Space p→L[ℝ]Space d}{L:Space p→L[ℝ]Space d}
    (maps:Tendsto M atTop (𝓝 L)){x:ℕ→Space p}(esc:Tendsto (fun i=>‖x i‖) atTop atTop)
    {r:Space d}(finite:Tendsto (fun i=>M i (x i)) atTop (𝓝 r)):
    finrank ℝ L.toLinearMap.range<p:=by
  let v (i:ℕ):=‖x i‖⁻¹•x i
  have inside(i):v i∈closedBall (0:Space p) 1:=by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    by_cases h:‖x i‖=0 <;> simp [h]
  obtain ⟨w,_,φ,mono,wlim⟩:=(isCompact_closedBall (0:Space p) 1).tendsto_subseq inside
  have normOne:‖w‖=1:=by
    apply tendsto_nhds_unique wlim.norm
    apply tendsto_const_nhds.congr'
    filter_upwards [(esc.comp mono.tendsto_atTop).eventually_gt_atTop 0] with i pos
    change _=‖‖x (φ i)‖⁻¹ • x (φ i)‖
    change 0<‖x (φ i)‖ at pos;simp [norm_smul,pos.ne']
  have van:Tendsto (fun i=>M i (v i)) atTop (𝓝 0):=by
    have l: Tendsto (fun i=>‖x i‖⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp esc
    simpa only [v,map_smul,zero_smul] using l.smul finite
  have ct:Continuous (fun z:(Space p→L[ℝ]Space d) × Space p=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have nw:L w=0:=tendsto_nhds_unique (ct.continuousAt.tendsto.comp ((maps.comp mono.tendsto_atTop).prodMk_nhds wlim)) (van.comp mono.tendsto_atTop)
  have nonbot:L.toLinearMap.ker≠⊥:=by intro h;have hw:w∈L.toLinearMap.ker:=nw;rw [h] at hw;have wz:w=0:=hw;simp [wz] at normOne
  have positive:=Submodule.one_le_finrank_iff.mpr nonbot
  have dim:=L.toLinearMap.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi,Fintype.card_fin] at dim
  omega

theorem matrix_converges {k n:ℕ}(M:ℕ→Matrix (Fin k) (Fin n) ℝ)(N:Matrix (Fin k) (Fin n) ℝ)
    (h:∀i j,Tendsto (fun t=>M t i j) atTop (𝓝 (N i j))):
    Tendsto (fun t=>(M t).mulVecLin.toContinuousLinearMap) atTop (𝓝 N.mulVecLin.toContinuousLinearMap):=by
  let F (A:Matrix (Fin k) (Fin n) ℝ):Space n→L[ℝ]Space k:=A.mulVecLin.toContinuousLinearMap
  have cont:Continuous F:=continuous_clm_apply.mpr (fun v=>continuous_pi (fun i=>by
    change Continuous (fun A:Matrix (Fin k) (Fin n) ℝ=>∑j,A i j*v j)
    exact continuous_finsetSum _ (fun j _=>by fun_prop)))
  exact cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (h i)))

theorem realRowsAt_converges (N:Matrix (Fin d) (Fin p) ℝ):Tendsto (fun m=>(realRowsAt N m).mulVecLin.toContinuousLinearMap) atTop (𝓝 N.mulVecLin.toContinuousLinearMap):=
  matrix_converges _ _ (fun i j=>round_limit_real (N i j))
end EAC.ResultI.Phase15
end


