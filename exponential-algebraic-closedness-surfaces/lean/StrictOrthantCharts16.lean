module
public import StrictAtlasFan16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
def negativeImage (A:Space d→L[ℝ]Space n):Set (Space n):=A '' {v|∀i,v i≤0}
theorem negativeImage_closed (A:Space d→L[ℝ]Space n):IsClosed (negativeImage A):=by
  apply isClosed_of_closure_subset
  intro v vv
  refine (Tropical.hoffman (fun i:Fin d=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin d=>ℝ) i) 0 A v ?_).1
  intro ε ep
  obtain ⟨_,⟨w,hw,rfl⟩,near⟩:=Metric.mem_closure_iff.mp vv ε ep
  exact ⟨w,hw,by simpa only [dist_eq_norm,norm_sub_rev] using near.le⟩
theorem negativeImage_smul (A:Space d→L[ℝ]Space n) (s:ℝ) (sp:0≤s) {v} (h:v∈negativeImage A):s • v∈negativeImage A:=by
  obtain ⟨w,hw,rfl⟩:=h
  exact ⟨s • w,fun i=>mul_nonpos_of_nonneg_of_nonpos sp (hw i),map_smul A s w⟩
def chartOffset (c:SignedChart W (marks f) d):Space n:=realRows (atlasOrder c) (fun _=>Real.log (2*c.rad))
theorem chart_log_cone (c:SignedChart W (marks f) d) {t:Vec d} (ht:t∈ball 0 (2*c.rad)) (tg:Torus (c.g t)):
    logvec (c.orig t)-(logUnit c t+chartOffset c)∈negativeImage (realRows (atlasOrder c)).toContinuousLinearMap:=by
  let A:=(realRows (atlasOrder c)).toContinuousLinearMap
  let T:={z:Vec d|Torus z}
  letI:(𝓝[T] t).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus d t)
  have cc:ContinuousAt (fun z=>logvec (c.orig z)) t:=by
    apply continuousAt_pi.mpr;intro i
    change ContinuousAt (fun z=>Real.log ‖c.orig z i‖) t
    exact ((continuous_apply i).continuousAt.comp (c.orig_an _ ht tg).continuousAt).norm.log (norm_ne_zero_iff.mpr (flip_torus c.mask tg i))
  apply (negativeImage_closed A).mem_of_tendsto ((cc.sub ((unit_ct c ht).add continuousAt_const)).continuousWithinAt (s:=T)).tendsto
  filter_upwards [self_mem_nhdsWithin (a:=t) (s:=T),mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with z tz zh
  let cst:Space d:=fun _=>Real.log (2*c.rad)
  refine ⟨logvec z-cst,fun i=>sub_nonpos.mpr ?_,?_⟩
  · have h:‖z i‖<2*c.rad:=(norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.mp zh)
    exact (Real.log_le_log (norm_pos_iff.mpr (tz i)) h.le)
  · rw [map_sub];change A (logvec z)-chartOffset c=logvec (c.orig z)-(logUnit c z+chartOffset c)
    have e:A (logvec z)=logvec (c.orig z)-logUnit c z:=by
      funext i
      have eq:c.orig z i=c.unit (.inl i) z*chi ((atlasOrder c) i) z:=c.mark (.inl i) z zh tz
      rw [show A (logvec z) i=wt ((atlasOrder c) i) (logvec z) from realRows_coord ..,←log_chi _ _ tz]
      change _=Real.log ‖c.orig z i‖-Real.log ‖c.unit (.inl i) z‖
      have nz:chi ((atlasOrder c) i) z≠0:=mon_torus (fun _:Fin 1=>(atlasOrder c) i) tz 0
      rw [eq,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (c.unit_at (.inl i) _ zh).2) (norm_ne_zero_iff.mpr nz)];ring
    rw [e];abel
end EAC.ResultI.Phase15
end

