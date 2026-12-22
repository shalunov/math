module
public import WeightedSheetTrace15
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Analytic.CPolynomial
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ContinuousAlternatingMap
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {e n m:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e} {u:Vec e}

abbrev RealForm (n m:ℕ):=Vec n→Vec n [⋀^Fin m]→L[ℝ] ℂ

def branchForm (ω:RealForm n m) (g:Vec e→Vec n) (v:Vec e):Vec e [⋀^Fin m]→L[ℝ] ℂ:=
  (ω (g v)).compContinuousLinearMap (fderiv ℝ g v)

theorem branchForm_local (ω:RealForm n m) (v:Vec e) (f g:Vec e→Vec n) (eq:f=ᶠ[𝓝 v]g):
    branchForm ω f v=branchForm ω g v:=by rw [branchForm,branchForm,eq.self_of_nhds,eq.fderiv_eq]

theorem branchForm_contDiff (ω:RealForm n m) (hω:ContDiff ℝ 1 ω) {g:Vec e→Vec n} (ag:AnalyticAt ℂ g u):
    ContDiffAt ℝ 1 (branchForm ω g) u:=by
  have dg:ContDiffAt ℝ 2 g u:=(ag.contDiffAt (n:=2)).restrict_scalars ℝ
  have hdf:ContDiffAt ℝ 1 (fderiv ℝ g) u:=dg.fderiv_right (by norm_num)
  have hco:ContDiffAt ℝ 1 (fun v=>(compContinuousLinearMapCLM (fderiv ℝ g v) : (Vec n [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] (Vec e [⋀^Fin m]→L[ℝ] ℂ))) u:=
    ((analyticAt_compContinuousLinearMapCLM (ι:=Fin m) (G:=ℂ) (fderiv ℝ g u)).contDiffAt).comp u hdf
  exact hco.clm_apply (hω.contDiffAt.comp u (dg.of_le (by norm_num)))

theorem trace_contDiff (ω:RealForm n m) (hω:ContDiff ℝ 1 ω) (F:FiberFrame S π u):
    ContDiffAt ℝ 1 (frameTrace S π (branchForm ω)) u:=by
  have eq:=frameTrace_local (branchForm ω) (branchForm_local ω) F
  exact (ContDiffAt.sum (fun i _=>branchForm_contDiff ω hω (F.good.self_of_nhds.1 i))).congr_of_eventuallyEq eq

theorem trace_d (ω:RealForm n m) (hω:ContDiff ℝ 1 ω) (F:FiberFrame S π u):
    extDeriv (frameTrace S π (branchForm ω)) u=frameTrace S π (branchForm (extDeriv ω)) u:=by
  have eq:=frameTrace_local (branchForm ω) (branchForm_local ω) F
  rw [eq.extDeriv_eq,frameTrace_eq _ (branchForm_local _) F]
  have ai:=F.good.self_of_nhds.1
  calc
    _ = ∑i:F.J,extDeriv (branchForm ω (F.g i)) u:=by
      unfold extDeriv
      rw [fderiv_fun_sum (fun i _=>(branchForm_contDiff ω hω (ai i)).differentiableAt one_ne_zero),←alternatizeUncurryFinCLM_apply,_root_.map_sum]
      rfl
    _ = _:=by
      apply Finset.sum_congr rfl;intro i _
      exact extDeriv_pullback (hω.differentiable one_ne_zero _) (((ai i).contDiffAt (n:=2)).restrict_scalars ℝ) (by simp)

end EAC.ResultI.Weighted15
end
