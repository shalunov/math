module
public import StrictOrthantCharts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
theorem chart_log_cone_uniform (c:SignedChart W (marks f) d):
    ∃K:ℝ,∀p∈W,Toric16.embed p.2∈c.draw '' closedBall 0 c.rad→Torus p.2 →
      ∃v∈negativeImage (realRows (atlasOrder c)).toContinuousLinearMap,‖logvec p.2-v‖≤K:=by
  have incl:closedBall (0:Vec d) c.rad⊆ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive])
  obtain ⟨K,bd⟩:=(isCompact_closedBall (0:Vec d) c.rad).exists_bound_of_continuousOn
    (show ContinuousOn (fun x=>logUnit c x+chartOffset c) (closedBall 0 c.rad) from fun _ ht=>((unit_ct c (incl ht)).add continuousAt_const).continuousWithinAt)
  refine ⟨K,fun p _ ⟨t,ht,im⟩ tor=>?_⟩
  have raw:c.g t=flip c.mask p.2:=(cube_open c.mask).injective (im.trans (cube_torus _ tor).symm)
  have e:c.orig t=p.2:=by change Toric16.flip _ (c.g t)=_;rw [raw,flip_twice]
  refine ⟨logvec (c.orig t)-(logUnit c t+chartOffset c),chart_log_cone c (incl ht) (raw ▸ flip_torus _ tor),?_⟩
  simpa [e] using bd t ht

theorem cone_cover (fib:Model W d) (B:Finset (SignedChart W (marks f) d))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad):
    ∀w∈Trop W,∃c∈B,w∈negativeImage (realRows (atlasOrder c)).toContinuousLinearMap:=by
  classical
  intro w hw
  obtain ⟨p,mem,b,pos,zero,lim⟩:=realized_dir fib w hw
  have pick(l:ℕ):∃c∈B,Toric16.embed (p l).2∈c.draw '' closedBall 0 c.rad:=
    by obtain ⟨c,hc,hit⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨_,⟨p l,mem l,rfl⟩,rfl⟩)); exact ⟨c,hc,hit⟩
  obtain ⟨c,inB,fr⟩:=((B.finite_toSet).frequently_exists).mp (show ∃ᶠ l:ℕ in atTop,∃c∈(↑B:Set (SignedChart W (marks f) d)),Toric16.embed (p l).2∈c.draw '' closedBall 0 c.rad from (Frequently.of_forall pick))
  choose j large enters using fun l:ℕ=>frequently_atTop.mp fr l
  have jt:Tendsto j atTop atTop:=tendsto_atTop_mono large tendsto_id
  obtain ⟨M,est⟩:=chart_log_cone_uniform c
  choose v inside near using fun l=>est _ (mem _) (enters l) (fib.closed.1 _ (mem _))
  refine ⟨c,inB,(negativeImage_closed (realRows (atlasOrder c)).toContinuousLinearMap).mem_of_tendsto (b:=atTop (α:=ℕ)) (f:=fun l=>b (j l) • v l) ?_ (.of_forall (fun l=>negativeImage_smul _ _ (pos _).le (inside l)))⟩
  have little:Tendsto (fun l=>b (j l) • (logvec (p (j l)).2-v l)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _=>norm_nonneg _) (fun l=>?_) (show Tendsto (fun l=>b (j l)*M) atTop (𝓝 0) by simpa using (zero.comp jt).mul_const M)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos _)];exact mul_le_mul_of_nonneg_left (near l) (pos _).le
  simpa only [Function.comp_apply,Pi.sub_apply,smul_sub,sub_sub_cancel,sub_zero] using (lim.comp jt).sub little
end EAC.ResultI.Phase15
end
