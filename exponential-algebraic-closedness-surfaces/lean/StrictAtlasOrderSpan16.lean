module
public import StrictEveryInitial16
public import StrictIntrinsicAtlas16
public import TropicalActualFan15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
def marks (f:J→Vec n→ℂ):Fin n⊕J→Vec n→ℂ:=Sum.elim (fun i z=>z i) f
def atlasOrder (c:SignedChart W (marks f) d):Rows n d:=fun i=>c.order (.inl i)
def logUnit (c:SignedChart W (marks f) d) (t:Vec d):Space n:=fun i=>Real.log ‖c.unit (.inl i) t‖
theorem unit_ct (c:SignedChart W (marks f) d) {t:Vec d} (ht:t∈ball 0 (2*c.rad)):
    ContinuousAt (logUnit c) t:=by
  apply continuousAt_pi.mpr;intro i
  change ContinuousAt (fun z=>Real.log ‖c.unit (.inl i) z‖) t
  exact (c.unit_at (.inl i) t ht).1.continuousAt.norm.log (norm_ne_zero_iff.mpr (c.unit_at (.inl i) t ht).2)
theorem chart_log_span (c:SignedChart W (marks f) d) {t:Vec d} (ht:t∈ball 0 (2*c.rad)) (tg:Torus (c.g t)):
    logvec (c.orig t)-logUnit c t∈(realRows (atlasOrder c)).range:=by
  let A:=realRows (atlasOrder c)
  let T:={z:Vec d|Torus z}
  letI:(𝓝[T] t).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus d t)
  have cc:ContinuousAt (fun z=>logvec (c.orig z)) t:=by
    apply continuousAt_pi.mpr;intro i
    change ContinuousAt (fun z=>Real.log ‖c.orig z i‖) t
    exact ((continuous_apply i).continuousAt.comp (c.orig_an _ ht tg).continuousAt).norm.log (norm_ne_zero_iff.mpr (flip_torus c.mask tg i))
  apply A.range.closed_of_finiteDimensional.mem_of_tendsto ((cc.sub (unit_ct c ht)).continuousWithinAt (s:=T)).tendsto
  filter_upwards [self_mem_nhdsWithin (a:=t) (s:=T),mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with z tz zh
  refine ⟨logvec z,?_⟩
  funext i
  have eq:c.orig z i=c.unit (.inl i) z*chi ((atlasOrder c) i) z:=c.mark (.inl i) z zh tz
  rw [realRows_coord,←log_chi _ _ tz]
  change _=Real.log ‖c.orig z i‖-Real.log ‖c.unit (.inl i) z‖
  have nz:chi ((atlasOrder c) i) z≠0:=mon_torus (fun _:Fin 1=>(atlasOrder c) i) tz 0
  rw [eq,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (c.unit_at (.inl i) _ zh).2) (norm_ne_zero_iff.mpr nz)];ring

theorem chart_log_uniform (c:SignedChart W (marks f) d):
    ∃K:ℝ,∀p∈W,Toric16.embed p.2∈c.draw '' closedBall 0 c.rad→Torus p.2 →
      ∃v∈(realRows (atlasOrder c)).range,‖logvec p.2-v‖≤K:=by
  have incl:closedBall (0:Vec d) c.rad⊆ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive])
  obtain ⟨K,bd⟩:=(isCompact_closedBall (0:Vec d) c.rad).exists_bound_of_continuousOn
    (show ContinuousOn (logUnit c) (closedBall 0 c.rad) from fun _ ht=>(unit_ct c (incl ht)).continuousWithinAt)
  refine ⟨K,fun p _ ⟨t,ht,im⟩ tor=>?_⟩
  have raw:c.g t=flip c.mask p.2:=(cube_open c.mask).injective (im.trans (cube_torus _ tor).symm)
  have e:c.orig t=p.2:=by change Toric16.flip _ (c.g t)=_;rw [raw,flip_twice]
  refine ⟨logvec (c.orig t)-logUnit c t,chart_log_span c (incl ht) (raw ▸ flip_torus _ tor),?_⟩
  simpa [e] using bd t ht
end EAC.ResultI.Phase15
end
