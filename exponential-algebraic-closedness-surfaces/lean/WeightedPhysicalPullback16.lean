module
public import WeightedHonestMixedGain16
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ}
theorem second_eval {H:Vec n→ℝ}{x:Vec n}(hs:ContDiffAt ℝ 2 H x)(u v:Vec n):
    second H x u v=fderiv ℝ (fderiv ℝ H) x u v:=by
  have d:=(hs.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  exact congrArg (fun L:Vec n→L[ℝ]ℝ=>L u) (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x d.hasFDerivAt).fderiv)
theorem second_pull {H:Vec n→ℝ}{g:Vec m→Vec n}{x:Vec m}(ag:AnalyticAt ℂ g x)(hs:ContDiffAt ℝ 2 H (g x))(u v:Vec m):
    second (H∘g) x u v=second H (g x) (fderiv ℂ g x u) (fderiv ℂ g x v)+
       fderiv ℝ H (g x) (fderiv ℂ (fderiv ℂ g) x u v):=by
  have dh:=(hs.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have dv:=((ContinuousLinearMap.apply ℂ (Vec n) v).hasFDerivAt.comp x ag.fderiv.differentiableAt.hasFDerivAt)
  have da:=ag.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have germ:(fun q=>fderiv ℝ (H∘g) q v)=ᶠ[𝓝 x] (fun q=>(fderiv ℝ H (g q)) (fderiv ℂ g q v)):=by
    have ed:=hs.eventually (by decide)
    filter_upwards [ag.eventually_analyticAt,ag.continuousAt ed] with q aq hq
    change ContDiffAt ℝ 2 H (g q) at hq
    rw [(hq.differentiableAt (by decide)).hasFDerivAt.comp q (aq.differentiableAt.hasFDerivAt.restrictScalars ℝ) |>.fderiv];rfl
  rw [second,germ.fderiv_eq,second_eval hs]
  have a:HasFDerivAt (fun q=>(fderiv ℝ H (g q)) (fderiv ℂ g q v)) _ x:=
    (dh.hasFDerivAt.comp x da).clm_apply (dv.restrictScalars ℝ)
  rw [a.fderiv];simp [ContinuousLinearMap.comp_apply,add_comm]
theorem levi_pullback {H:Vec n→ℝ}{g:Vec m→Vec n}{x:Vec m}(ag:AnalyticAt ℂ g x)(hs:ContDiffAt ℝ 2 H (g x))(u v:Vec m):
    levi4 (H∘g) x u v=levi4 H (g x) (fderiv ℂ g x u) (fderiv ℂ g x v):=by
  simp only [levi4,second_pull ag hs,map_smul,ContinuousLinearMap.smul_apply,smul_smul,I_mul_I,neg_one_smul,map_neg];ring
theorem mixed_pullback {H K:Vec n→ℝ}{g:Vec m→Vec n}{x:Vec m}(ag:AnalyticAt ℂ g x)
    (hs:ContDiffAt ℝ 2 H (g x))(ks:ContDiffAt ℝ 2 K (g x))(u v:Vec m):
    mixedLevi (H∘g) (K∘g) x u v=mixedLevi H K (g x) (fderiv ℂ g x u) (fderiv ℂ g x v):=by
  simp only [mixedLevi,levi_pullback ag hs,levi_pullback ag ks]
end EAC.ResultI.Weighted15.Fan
end
