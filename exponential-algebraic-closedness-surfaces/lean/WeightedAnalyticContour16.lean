module
public import WeightedContourBank16
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn Set Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
theorem analytic_contour {F:(ℂ × ℂ) → ℂ}{U:Set ℂ}(uo:IsOpen U){c:ℂ}{r:ℝ}(rp:0≤r)
    (an:AnalyticOnNhd ℂ F (U ×ˢ sphere c r)):
    AnalyticOnNhd ℂ (fun x=>∮z in C(c,r),F (x,z)) U:=by
  apply DifferentiableOn.analyticOnNhd _ uo
  intro x hx
  obtain ⟨e,ep,small⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (uo.mem_nhds hx)
  let γ:=circleMap c r
  let T:=2*π
  let J:=Ioc (0:ℝ) T
  let K:=closedBall x e ×ˢ Icc (0:ℝ) T
  let v:=fun θ:ℝ=>deriv γ θ
  let H:=fun b θ=>v θ * F (b,γ θ)
  let A:=fun b θ=>v θ * fderiv ℂ F (b,γ θ) ((1:ℂ),(0:ℂ))
  have cv:Continuous v:=by dsimp [v,γ];simp_rw [deriv_circleMap];fun_prop
  have cg:Continuous γ:=by unfold γ;fun_prop
  have mem(b)(hb:b∈closedBall x e)(θ): (b,γ θ)∈U ×ˢ sphere c r:=⟨small hb,circleMap_mem_sphere c rp θ⟩
  have ch(b)(hb:b∈closedBall x e):Continuous (H b):=by
    apply continuous_iff_continuousAt.mpr;intro θ
    have pre:ContinuousAt (fun t:ℝ=>(b,γ t)) θ:=continuousAt_const.prodMk cg.continuousAt
    have hol:ContinuousAt (fun t:ℝ=>F (b,γ t)) θ:=(an _ (mem b hb θ)).continuousAt.comp (f:=fun t:ℝ=>(b,γ t)) pre
    exact cv.continuousAt.mul hol
  have ca(b)(hb:b∈closedBall x e):Continuous (A b):=by
    apply continuous_iff_continuousAt.mpr;intro θ
    have pre:ContinuousAt (fun t:ℝ=>(b,γ t)) θ:=continuousAt_const.prodMk cg.continuousAt
    have val:ContinuousAt (fun t:ℝ=>fderiv ℂ F (b,γ t)) θ:=((an _ (mem b hb θ)).contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero |>.comp (f:=fun t:ℝ=>(b,γ t)) pre
    exact cv.continuousAt.mul (val.clm_apply continuousAt_const)
  have joint:ContinuousOn (fun p:ℂ × ℝ=> ‖A p.1 p.2‖) K:=by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have pre:ContinuousAt (fun q:ℂ × ℝ=>(q.1,γ q.2)) p:=continuousAt_fst.prodMk (cg.continuousAt.comp continuousAt_snd)
    have val:ContinuousAt (fun q:ℂ × ℝ=>fderiv ℂ F (q.1,γ q.2)) p:=((an _ (mem _ hp.1 p.2)).contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero |>.comp (f:=fun q:ℂ × ℝ=>(q.1,γ q.2)) pre
    have v0:ContinuousAt (fun q:ℂ × ℝ=>v q.2) p:=cv.continuousAt.comp continuousAt_snd
    exact (v0.mul (val.clm_apply continuousAt_const)).norm
  obtain ⟨B,bb⟩:=((isCompact_closedBall x e).prod (isCompact_Icc (a:=(0:ℝ)) (b:=T))).bddAbove_image joint
  have dj(b)(hb:b∈closedBall x e)(θ):HasDerivAt (fun b=>H b θ) (A b θ) b:=by
    apply HasDerivAt.const_mul
    exact (an _ (mem b hb θ)).differentiableAt.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_id b).prodMk (hasDerivAt_const _ _))
  have cmp:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict J) (F:=H) (F':=A) (bound:=fun _=>B)
      (closedBall_mem_nhds x ep)
      (by filter_upwards [closedBall_mem_nhds x ep] with b hb;exact (ch b hb).aestronglyMeasurable)
      (((ch x (mem_closedBall_self ep.le)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      ((ca x (mem_closedBall_self ep.le)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ t b hb=>bb (mem_image_of_mem _ (show (b,θ)∈K from ⟨hb,⟨t.1.le,t.2⟩⟩)))
      (by exact integrable_const B)
      (ae_of_all _ fun θ b hb=>dj b hb θ)
  have eq:(fun b=>∮z in C(c,r),F (b,z))=(fun b=>∫θ in J,H b θ):=by
    funext b;rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)];rfl
  rw [eq];exact cmp.2.differentiableAt.differentiableWithinAt
end EAC.ResultI.Weighted15.Divisor16
end
