module
public import StrictIntrinsicAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Measure
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)}
theorem regular_lifts_shrink {f:J→Vec n→ℂ} (fib:Model W d) (π:Vec n→Vec d) (ap:∀x,AnalyticAt ℂ π x)
    (B:Finset (SignedChart W f d))
    (core:SignedChart W f d→Set (Vec d)) (sub:∀c,core c⊆closedBall 0 c.rad)
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' core c):
    ∀ᵐ y:Vec d,∀w∈W,π w.2=y→∃c∈B,∃t∈core c,
        Torus t ∧ c.orig t=w.2 ∧ (fderiv ℂ (c.base π) t).det≠0:=by
  have each(c:{c//c∈B}):∀ᵐ y:Vec d,∀t∈closedBall 0 c.1.rad,Torus (c.1.g t)→c.1.base π t=y→
      Torus t ∧ (fderiv ℂ (c.1.base π) t).det≠0:=c.1.clean π ap
  filter_upwards [ae_all_iff.mpr each] with y clean w hw wy
  have tr:=fib.closed.1 _ hw
  obtain ⟨c,hc,t,ht,hit⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨_,⟨w,hw,rfl⟩,rfl⟩))
  have raw:c.g t=flip c.mask w.2:=(cube_open c.mask).injective (hit.trans (cube_torus _ tr).symm)
  have eq:c.orig t=w.2:=by change flip c.mask (c.g t)=_;rw [raw,flip_twice]
  obtain ⟨t0,det⟩:=clean ⟨c,hc⟩ t (sub c ht) (raw ▸ flip_torus _ tr) ((congrArg π eq).trans wy)
  exact ⟨c,hc,t,ht,t0,eq,det⟩
end EAC.ResultI.Toric16.General16
end
