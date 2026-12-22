module
public import WeightedSmoothGermOrderRead16
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
open Filter Metric Set Topology
open scoped Classical NNReal
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.StrictCone
variable {d:ℕ}
theorem approximation_of_derivative {f:Vec d→Vec d}{x:Vec d}{R:ℝ}{c:ℝ≥0}(L:Vec d≃L[ℂ]Vec d)
    (an:AnalyticOnNhd ℂ f (ball x R))
    (diff:∀y∈ball x R,‖fderiv ℂ f y-L.toContinuousLinearMap‖≤c):
    ApproximatesLinearOn f L.toContinuousLinearMap (ball x R) c:=by
  intro u hu v hv
  exact (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le' (fun y h=>(an y h).differentiableAt) diff hv hu
theorem close_injective {L:Vec d≃L[ℂ]Vec d}{F:Vec d→L[ℂ]Vec d}{c:ℝ}
    (bd:‖F-L.toContinuousLinearMap‖≤c)(cp:0≤c)(small:c*‖L.symm.toContinuousLinearMap‖<1):
    Function.Injective F:=by
  apply LinearMap.ker_eq_bot.mp;rw [Submodule.eq_bot_iff]
  intro u hu
  have zero:F u=0:=hu
  by_contra ne
  have pos:0<‖u‖:=norm_pos_iff.mpr ne
  have a:‖L u‖≤c*‖u‖:=by
    have e:=(F-L.toContinuousLinearMap).le_opNorm u
    simpa only [ContinuousLinearMap.sub_apply,zero,zero_sub,norm_neg,ContinuousLinearEquiv.coe_coe] using e.trans (mul_le_mul_of_nonneg_right bd pos.le)
  have b:‖u‖≤‖L.symm.toContinuousLinearMap‖*‖L u‖:=by simpa using L.symm.toContinuousLinearMap.le_opNorm (L u)
  have h:=b.trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))
  nlinarith [mul_lt_mul_of_pos_right small pos]
theorem quantitative_inverse {f:Vec d→Vec d}{x:Vec d}{R r:ℝ}{c:ℝ≥0}(L:Vec d≃L[ℂ]Vec d)
    (rr:0≤r)(lt:r<R)(an:AnalyticOnNhd ℂ f (ball x R))
    (diff:∀y∈ball x R,‖fderiv ℂ f y-L.toContinuousLinearMap‖≤c)
    (gap:c<‖L.symm.toContinuousLinearMap‖₊⁻¹):
    let h:ℝ≥0:=‖L.symm.toContinuousLinearMap‖₊⁻¹-c
    ∃g:Vec d→Vec d,g (f x)=x ∧
      (∀y∈closedBall (f x) ((h:ℝ)*r),f (g y)=y ∧ g y∈ball x R ∧ AnalyticAt ℂ g y) ∧
      ∀u∈closedBall (f x) ((h:ℝ)*r),∀v∈closedBall (f x) ((h:ℝ)*r),dist (g u) (g v)≤(h:ℝ)⁻¹*dist u v:=by
  intro h
  let ap:=approximation_of_derivative L an diff
  let hc:Subsingleton (Vec d) ∨ c<‖L.symm.toContinuousLinearMap‖₊⁻¹:=.inr gap
  let e:=ap.toOpenPartialHomeomorph f (ball x R) hc isOpen_ball
  have dom:closedBall (f x) ((h:ℝ)*r)⊆e.target:=by
    simpa only [h,NNReal.coe_sub gap.le] using ap.closedBall_subset_target hc isOpen_ball rr (closedBall_subset_ball lt)
  have px:x∈e.source:=mem_ball_self (rr.trans_lt lt)
  have nn:0<‖L.symm.toContinuousLinearMap‖₊:=by by_contra! no;rw [nonpos_iff_eq_zero.mp no,inv_zero] at gap;exact (not_lt_of_ge c.coe_nonneg) (by exact_mod_cast gap)
  have small:(c:ℝ)*‖L.symm.toContinuousLinearMap‖<1:=by
    have eq:(c:ℝ)<(‖L.symm.toContinuousLinearMap‖)⁻¹:=by exact_mod_cast gap
    rw [←one_div] at eq;exact (lt_div_iff₀ (by exact_mod_cast nn)).mp eq
  refine ⟨e.symm,e.left_inv px,?_,?_⟩
  · intro y hy;let hm:=dom hy
    have ps:e.symm y∈ball x R:=e.map_target hm
    have fy:f (e.symm y)=y:=e.right_inv hm
    refine ⟨fy,ps,?_⟩
    obtain ⟨u,au,left,_⟩:=analytic_inverse_germ (an _ ps) (close_injective (diff _ ps) c.coe_nonneg small)
    have ay:AnalyticAt ℂ u y:=fy ▸ au
    apply ay.congr
    have ne:Tendsto e.symm (𝓝 y) (𝓝 (e.symm y)):=e.symm.continuousAt hm
    filter_upwards [ne.eventually left,e.open_target.mem_nhds hm] with z hz inT
    simpa only [show f (e.symm z)=z from e.right_inv inT] using hz
  · intro u hu v hv
    let ps:↥(ball x R):=⟨e.symm u,e.map_target (dom hu)⟩
    let qs:↥(ball x R):=⟨e.symm v,e.map_target (dom hv)⟩
    have le:dist (e.symm u) (e.symm v)≤(h:ℝ)⁻¹*dist (f (e.symm u)) (f (e.symm v)):= (ap.antilipschitzWith hc).le_mul_dist ps qs
    simpa only [show f (e.symm u)=u from e.right_inv (dom hu),show f (e.symm v)=v from e.right_inv (dom hv)] using le
end EACJensen16.Raw16
end
