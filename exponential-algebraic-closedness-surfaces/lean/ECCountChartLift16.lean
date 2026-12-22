module
public import ECCountGrassmann16
public import StrictAtlasOrderSpan16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}[Fintype J]{W:Set (Point n)}{f:J→Vec n→ℂ}
def principalLogs (y:Vec n):Vec n:=fun i=>Complex.log (y i)

/-- Even if the compact covering atlas represents a torus point by a
coordinate-face parameter, sample genuinely toric parameters with the
original local complex logarithms (not an inferred principal-arg limit). -/
theorem toric_chart_sample (c:SignedChart W f d){t:Vec d}(ht:t∈closedBall 0 c.rad){y:Vec n}
    (ty:Torus y)(eq:c.draw t=Toric16.embed y){ε:ℝ}(ep:0<ε):
    ∃w:Vec d,Torus w ∧w∈ball 0 (2*c.rad) ∧dist w t<ε ∧∃a:Vec n,
      expo a=c.orig w ∧‖a-principalLogs y‖<ε:=by
  have raw:c.g t=flip c.mask y:=(cube_open c.mask).injective (eq.trans (cube_torus _ ty).symm)
  have cy:c.orig t=y:=by change flip c.mask (c.g t)=y;rw [raw,flip_twice]
  have big:t∈ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive]) ht
  have ao:=c.orig_an t big (raw ▸ flip_torus _ ty)
  let g(z:Vec d):=liftedLog y (c.orig z)
  have gz:g t=0:=by funext i;change Complex.log ((y i)⁻¹*c.orig t i)=0;rw [cy,inv_mul_cancel₀ (ty i),Complex.log_one]
  have an:AnalyticAt ℂ g t:=analyticAt_pi_iff.mpr (fun i=>by
    change AnalyticAt ℂ (fun z=>Complex.log ((y i)⁻¹*c.orig z i)) t
    exact ((analyticAt_const (v:=(y i)⁻¹)).mul (analyticAt_pi_iff.mp ao i)).clog (by change (y i)⁻¹*c.orig t i∈Complex.slitPlane;rw [cy,inv_mul_cancel₀ (ty i)];exact Complex.one_mem_slitPlane))
  have within:∀ᶠz in 𝓝 t,‖g z‖<ε:=an.continuousAt.norm.tendsto.eventually_lt_const (by rw [gz,norm_zero];exact ep)
  have nv:∀ᶠz in 𝓝 t,z∈ball t ε:=ball_mem_nhds t ep
  have bv:∀ᶠz in 𝓝 t,z∈ball 0 (2*c.rad):=isOpen_ball.mem_nhds big
  obtain ⟨w,⟨small,near,b⟩,tor⟩:=mem_closure_iff_nhds.mp (Weighted15.dense_full_torus d t) _ (within.and (nv.and bv))
  refine ⟨w,tor,b,near,principalLogs y+g w,?_,by simpa only [add_sub_cancel_left] using small⟩
  have tw:Torus (c.orig w):=flip_torus c.mask ((c.genuine w b tor).1)
  funext i
  change Complex.exp (Complex.log (y i)+Complex.log ((y i)⁻¹*c.orig w i))=_
  rw [Complex.exp_add,Complex.exp_log (ty i),Complex.exp_log (mul_ne_zero (inv_ne_zero (ty i)) (tw i)),←mul_assoc,mul_inv_cancel₀ (ty i),one_mul]

theorem chart_covers_samples (C:Finset (SignedChart W f d))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈C,c.draw '' closedBall 0 c.rad)
    {y:Vec n}(ym:(0,y)∈W)(ty:Torus y){ε:ℝ}(ep:0<ε):
    ∃c∈C,∃t∈closedBall 0 c.rad,∃w:Vec d,Torus w ∧w∈ball 0 (2*c.rad) ∧dist w t<ε ∧∃a:Vec n,expo a=c.orig w ∧‖a-principalLogs y‖<ε:=by
  obtain ⟨c,cm,t,ht,eq⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨y,⟨(0,y),ym,rfl⟩,rfl⟩))
  exact ⟨c,cm,t,ht,toric_chart_sample c ht ty eq ep⟩
end EAC.ResultI.Phase15
end

