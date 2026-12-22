module
public import StrictAnalyticRankChart15
public import WeightedEtaleParameters15
public import Mathlib.Algebra.MvPolynomial.PDeriv
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Weighted15
variable {R ι:Type} [CommRing R] [Fintype ι]

/-- Changing coefficients and changing variables are jointly holomorphic
for each actual finite multivariate polynomial. -/
theorem eval_analytic_family {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f:E→(R→+*ℂ)) (x:E→ι→ℂ) (a:E) (hf:∀r,AnalyticAt ℂ (fun u=>f u r) a)
    (hx:∀i,AnalyticAt ℂ (fun u=>x u i) a) (p:MvPolynomial ι R) :
    AnalyticAt ℂ (fun u=>eval₂Hom (f u) (x u) p) a := by
  induction p using MvPolynomial.induction_on with
  | C c=>simpa only [eval₂Hom_C] using hf c
  | add p q hp hq=>simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp=>simpa only [map_mul,eval₂Hom_X',Pi.mul_def] using hp.mul (hx i)

theorem poly_analytic_at (f:R→+*ℂ) (p:MvPolynomial ι R) (x:ι→ℂ) :
    AnalyticAt ℂ (fun y=>eval₂Hom f y p) x :=
  eval_analytic_family (fun _=>f) id x (fun _=>analyticAt_const)
    (fun i=>(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:ι=>ℂ) i).analyticAt x) p

/-- The ordinary complex differential in a basis direction is evaluation
of the formal Jacobian entry over ANY coefficient ring. -/
theorem fderiv_eval_single [DecidableEq ι] (f:R→+*ℂ) (p:MvPolynomial ι R) (x:ι→ℂ) (i:ι) :
    fderiv ℂ (fun y=>eval₂Hom f y p) x (Pi.single i 1)=eval₂Hom f x (pderiv i p) := by
  have diff (q:MvPolynomial ι R):DifferentiableAt ℂ (fun y=>eval₂Hom f y q) x:=
    (poly_analytic_at f q x).differentiableAt
  induction p using MvPolynomial.induction_on with
  | C c=>simp [pderiv_C]
  | add p q hp hq=>
    simp only [map_add]
    rw [fderiv_fun_add (diff p) (diff q)]
    exact congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [map_mul,eval₂Hom_X',pderiv_mul,map_add]
    rw [fderiv_fun_mul (diff p) (differentiableAt_apply j x)]
    rw [(hasFDerivAt_apply j x (𝕜:=ℂ)).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul,hp,pderiv_X,Pi.single_apply]
    split_ifs <;> simp_all [mul_comm,add_comm]
end EAC.ResultI.Weighted15
end
