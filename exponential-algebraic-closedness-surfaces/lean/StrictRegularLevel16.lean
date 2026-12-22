module
public import StrictCurveAmoeba16
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
variable {f:ℂ→ℂ} {x:ℂ}
theorem punctured_derivative (an:AnalyticAt ℂ f x) (move:∃ᶠz in 𝓝 x,f z≠f x):
    ∀ᶠz in 𝓝[≠] x,deriv f z≠0:=by
  have iso:=an.deriv.eventually_eq_or_eventually_ne (analyticAt_const (v:=0))
  apply iso.resolve_left
  intro zero
  have near:=((isOpen_analyticAt ℂ f).eventually_mem an).and zero
  obtain ⟨r,rp,all⟩:=Metric.mem_nhds_iff.mp near
  have same:EqOn f (fun _=>f x) (ball x r):=isOpen_ball.eqOn_of_deriv_eq (convex_ball x r).isPreconnected
    (fun z hz=>(all hz).1.differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun z hz=>by simp only [deriv_const];exact (all hz).2) (mem_ball_self rp) rfl
  exact move (Filter.mem_of_superset (ball_mem_nhds x rp) (fun z hz nz=>nz (same hz)))

/-- At a genuinely varying scalar holomorphic germ, every small
neighborhood contains a REGULAR point with the same real part of the
value. In particular the prescribed-real-level intersection can be made
transverse without shifting that real level. -/
theorem regular_same_real (an:AnalyticAt ℂ f x) (move:∃ᶠz in 𝓝 x,f z≠f x) (S:Set ℂ) (near:S∈𝓝 x):
    ∃z∈S,z≠x∧(f z).re=(f x).re∧deriv f z≠0:=by
  have op:=an.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left (fun h=>move (h.mono (fun z eq ne=>ne eq)))
  have d:=punctured_derivative an move
  have sm:S∩{z|z≠x→deriv f z≠0}∈𝓝 x:=inter_mem near (eventually_nhdsWithin_iff.mp d)
  have im:f '' (S∩{z|z≠x→deriv f z≠0})∈𝓝 (f x):=op (Filter.image_mem_map sm)
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp im
  let u:ℂ:=f x+(r/2:ℝ)*Complex.I
  have nz:u≠f x:=by
    intro eq;have h:=congrArg Complex.im eq;simp [u] at h;linarith
  have ball:u∈Metric.ball (f x) r:=by
    change dist (f x+(r/2:ℝ)*Complex.I) (f x)<r
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)];linarith
  obtain ⟨z,⟨zs,zd⟩,eq⟩:=inside ball
  have diff:z≠x:=fun e=>nz (eq.symm.trans (congrArg f e))
  exact ⟨z,zs,diff,by rw [eq];simp [u],zd diff⟩
end EAC.ResultI.Phase15
end
