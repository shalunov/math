module
public import WeightedMixedCofactor15
public import StrictWeakWirtinger15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure Matrix Module MvPolynomial
open scoped ComplexConjugate Classical
namespace EAC.ResultI.Weighted15
open StrictCone (dZ axis)
variable {n d r:ℕ}

theorem evalAt_analytic (p:MvPolynomial (Fin n) ℂ) (x:Vec n):AnalyticAt ℂ (fun v:Vec n=>eval v p) x:=by
  apply p.induction_on (fun k=>?_) (fun a b ha hb=>?_) fun a i ha=>?_
  · simp [analyticAt_const]
  · simpa only [map_add] using ha.fun_add hb
  · simp only [map_mul,eval_X]
    apply AnalyticAt.fun_mul ha
    exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt x

def projected (p:Fin r→MvPolynomial (Fin n) ℂ) (g:Vec d→Vec n) (x:Vec d) (j:Fin r):ℂ:=eval (g x) (p j)
theorem projected_analytic (p:Fin r→MvPolynomial (Fin n) ℂ) {g:Vec d→Vec n} {x:Vec d} (ag:AnalyticAt ℂ g x):
    AnalyticAt ℂ (projected p g) x:=analyticAt_pi_iff.mpr fun j=>(evalAt_analytic (p j) (g x)).comp ag

def graphFlux (ψ:Vec n→ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (j:Fin (r+1)) (g:Vec (r+1)→Vec n):Vec (r+1)→ℂ:=
  mixedFlux (ψ∘g) (projected p g) (projected q g) axis j

def graphBdry (ψ:Vec n→ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (g:Vec (r+1)→Vec n):Vec (r+1)→ℂ:=
  mixedBdry (ψ∘g) (projected p g) (projected q g) axis

theorem graphFlux_local (ψ:Vec n→ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (j:Fin (r+1)) (u:Vec (r+1)) (g h:Vec (r+1)→Vec n) (eq:g=ᶠ[𝓝 u]h):graphFlux ψ p q j g u=graphFlux ψ p q j h u:=by
  have proj {k:ℕ} (p:Fin k→MvPolynomial (Fin n) ℂ):projected p g=ᶠ[𝓝 u]projected p h:=eq.mono fun x hx=>by change (fun j=>eval (g x) (p j))=fun j=>eval (h x) (p j);rw [hx]
  simp only [graphFlux,mixedFlux,hVolume,Function.comp_apply,eq.self_of_nhds,(proj p).fderiv_eq,(proj q).fderiv_eq]

theorem graphBdry_local (ψ:Vec n→ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (u:Vec (r+1)) (g h:Vec (r+1)→Vec n) (eq:g=ᶠ[𝓝 u]h):graphBdry ψ p q g u=graphBdry ψ p q h u:=by
  have proj {k:ℕ} (p:Fin k→MvPolynomial (Fin n) ℂ):projected p g=ᶠ[𝓝 u]projected p h:=eq.mono fun x hx=>by change (fun j=>eval (g x) (p j))=fun j=>eval (h x) (p j);rw [hx]
  have cf:ψ∘g=ᶠ[𝓝 u]ψ∘h:=eq.fun_comp ψ
  simp only [graphBdry,mixedBdry,hVolume,dZ,cf.fderiv_eq,(proj p).fderiv_eq,(proj q).fderiv_eq]

theorem graphFlux_c1 (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (j:Fin (r+1)) {u:Vec (r+1)} {g:Vec (r+1)→Vec n} (ag:AnalyticAt ℂ g u):ContDiffAt ℝ 1 (graphFlux ψ p q j g) u:=by
  have c {k:ℕ} (p:Fin k→MvPolynomial (Fin n) ℂ) (v:Fin k→Vec (r+1)):
      ContDiffAt ℝ 1 (fun y=>hVolume (projected p g) y v) u:=by
    have an:=projected_analytic p ag
    let F:=projected p g
    have co:ContDiffAt ℂ 1 (fun y=>(ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℂ F y) : (Vec k [⋀^Fin k]→L[ℂ] ℂ) →L[ℂ] (Vec (r+1) [⋀^Fin k]→L[ℂ] ℂ))) u:=
      ((ContinuousAlternatingMap.analyticAt_compContinuousLinearMapCLM (ι:=Fin k) (G:=ℂ) (fderiv ℂ F u)).contDiffAt).comp u an.fderiv.contDiffAt
    have c1:ContDiffAt ℂ 1 (hVolume F) u:=co.clm_apply (contDiffAt_const (c:=StrictCone.stdVolume k))
    exact ((ContinuousAlternatingMap.apply ℂ _ ℂ v).contDiff.contDiffAt.comp u c1).restrict_scalars ℝ
  exact ((sm.contDiffAt.comp u (ag.contDiffAt.restrict_scalars ℝ)).mul (c p _)).mul
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp u (c q _))

theorem graph_div (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    {u:Vec (r+1)} {g:Vec (r+1)→Vec n} (ag:AnalyticAt ℂ g u):
    ∑j,(-1:ℂ)^j.val*dZ (graphFlux ψ p q j g) u (axis j)=graphBdry ψ p q g u:=
  mixed_divergence _ _ _ _ _ ((sm.differentiable one_ne_zero _).comp u (ag.differentiableAt.restrictScalars ℝ))
    (projected_analytic p ag) (projected_analytic q ag)

theorem dZ_sum {I:Type*} (s:Finset I) (f:I→Vec d→ℂ) (u v:Vec d) (dif:∀i∈s,DifferentiableAt ℝ (f i) u):
    dZ (fun x=>∑i∈s,f i x) u v=∑i∈s,dZ (f i) u v:=by
  simp only [dZ,fderiv_fun_sum dif,_root_.sum_apply,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]

theorem compact_dZ {f:Vec d→ℂ} (sm:ContDiff ℝ 1 f) (hs:HasCompactSupport f) (v:Vec d):
    (∫x,dZ f x v ∂volume)=0:=by
  have h:=StrictCone.compact_wirtinger_parts (ν:=volume) f (fun _=>1) v hs sm (fun _ _=>contDiffAt_const)
  simpa [dZ] using h.symm

end EAC.ResultI.Weighted15
end
