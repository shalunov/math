module
public import WeightedTraceMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15
open StrictCone (cRad cRad_c1 radialCut radialCut_low radialCut_high radialCut_bounds)
variable {n r:ℕ}
def cutTest (ε:ℝ) (f:MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ) (x:Vec n):ℂ:=ψ x*cRad ε (eval x f)

theorem cutTest_c1 (ε:ℝ) (f:MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ):
    ContDiff ℝ 1 (cutTest ε f ψ):=sm.mul ((cRad_c1 ε).comp (contDiff_iff_contDiffAt.mpr fun x=>(evalAt_analytic f x).contDiffAt.restrict_scalars ℝ))

theorem cutTest_comp (ε:ℝ) (f:MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ) (hs:HasCompactSupport ψ):
    HasCompactSupport (cutTest ε f ψ):=hs.mul_right

theorem cutTest_mem {ε:ℝ} (ep:0<ε) (f:MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ) {x:Vec n} (mem:x∈tsupport (cutTest ε f ψ)):eval x f≠0:=by
  intro z
  have l:‖eval x f‖<ε:=by simpa [z] using ep
  have near:∀ᶠ y in 𝓝 x,‖eval y f‖<ε:= f.continuous_eval.norm.continuousAt.eventually_lt continuousAt_const l
  apply (notMem_tsupport_iff_eventuallyEq.mpr (near.mono fun y h=>?_)) mem
  change ψ y*(radialCut ε (eval y f):ℂ)=0
  rw [radialCut_low ep _ h.le,Complex.ofReal_zero,mul_zero]

theorem cutTest_split (ε:ℝ) (f:MvPolynomial (Fin n) ℂ) (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ) (g:Vec (r+1)→Vec n) (x:Vec (r+1)) (ag:AnalyticAt ℂ g x):
    graphBdry (cutTest ε f ψ) p q g x=cRad ε (eval (g x) f)*graphBdry ψ p q g x+errDensity ψ f p q ε g x:=by
  let a:Vec (r+1)→ℂ:=ψ∘g
  let b:Vec (r+1)→ℂ:=fun v=>cRad ε (eval (g v) f)
  have d1:DifferentiableAt ℝ a x:=(sm.differentiable one_ne_zero _).comp x (ag.differentiableAt.restrictScalars ℝ)
  have d2:DifferentiableAt ℝ b x:=((cRad_c1 ε).differentiable one_ne_zero _).comp x (((evalAt_analytic f _).comp ag).differentiableAt.restrictScalars ℝ)
  exact mixedBdry_mul a b _ _ _ _ d1 d2

theorem trace_cut_split (S:Set (Vec n)) (π:Vec n→Vec (r+1)) (ε:ℝ)
    (f:MvPolynomial (Fin n) ℂ) (D:MvPolynomial (Fin (r+1)) ℂ) (eq:∀x∈S,eval x f=eval (π x) D)
    (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (u:Vec (r+1)):
    frameTrace S π (graphBdry (cutTest ε f ψ) p q) u=cRad ε (eval u D)*frameTrace S π (graphBdry ψ p q) u+
      frameTrace S π (errDensity ψ f p q ε) u:=by
  by_cases h:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice h
    simp only [frameTrace,dif_pos h,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    have hit:F.g i u∈S∩π⁻¹' {u}:=F.good.self_of_nhds.2.2 ▸ mem_range_self i
    have pr:π (F.g i u)=u:=hit.2
    simpa only [eq _ hit.1,pr] using cutTest_split ε f ψ sm p q (F.g i) u (F.good.self_of_nhds.1 i)
  · simp [frameTrace,h]

theorem cRad_bound (ε:ℝ) (z:ℂ):‖cRad ε z‖≤1:=by
  simpa [cRad,abs_of_nonneg (radialCut_bounds ε z).1] using (radialCut_bounds ε z).2

theorem cRad_limit {z:ℂ} (nz:z≠0) (ε:ℕ→ℝ) (ep:∀m,0<ε m) (el:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun m=>cRad (ε m) z) atTop (𝓝 1):=by
  have near:∀ᶠ m in atTop,ε m<‖z‖/2:=el (gt_mem_nhds (by positivity))
  apply tendsto_const_nhds.congr'
  filter_upwards [near] with m hm
  simp [cRad,radialCut_high (ep m) z (by linarith : 2*ε m≤‖z‖)]
end EAC.ResultI.Weighted15
end
