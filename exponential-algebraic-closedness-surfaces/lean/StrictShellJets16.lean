module
public import StrictShellStokes16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone (axis)
variable {p:ℕ}
theorem grad_at {f:Vec p→ℝ}{L:Vec p→L[ℝ]ℝ}{x:Vec p}(h:HasFDerivAt f L x)(i:Fin p):
    gradient f x i=((L (axis i):ℂ)-Complex.I*(L (Complex.I • axis i):ℂ))/2:=by
  have d:HasFDerivAt (lift f) (Complex.ofRealCLM.comp L) x:=Complex.ofRealCLM.hasFDerivAt.comp x h
  rw [gradient,dz_eq,StrictCone.dZ,d.fderiv];rfl
theorem grad_comp {h:ℝ→ℝ}{f:Vec p→ℝ}{x:Vec p}(dh:DifferentiableAt ℝ h (f x))(df:DifferentiableAt ℝ f x):
    gradient (h∘f) x=((deriv h (f x):ℝ):ℂ) • gradient f x:=by
  funext i
  rw [grad_at (dh.hasDerivAt.comp_hasFDerivAt x df.hasFDerivAt)]
  change _=((deriv h (f x):ℝ):ℂ)*gradient f x i
  rw [grad_at df.hasFDerivAt];simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul];ring
theorem grad_mul {f g:Vec p→ℝ}{x:Vec p}(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
    gradient (f*g) x=(g x:ℂ) • gradient f x+(f x:ℂ) • gradient g x:=by
  funext i;rw [grad_at (df.hasFDerivAt.mul dg.hasFDerivAt)]
  change _=(g x:ℂ)*gradient f x i+(f x:ℂ)*gradient g x i
  rw [grad_at df.hasFDerivAt,grad_at dg.hasFDerivAt]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul];ring
theorem grad_sub {f g:Vec p→ℝ}{x:Vec p}(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
    gradient (f-g) x=gradient f x-gradient g x:=by
  funext i;rw [grad_at (df.hasFDerivAt.sub dg.hasFDerivAt)]
  change _=gradient f x i-gradient g x i
  rw [grad_at df.hasFDerivAt,grad_at dg.hasFDerivAt];simp only [ContinuousLinearMap.sub_apply,Complex.ofReal_sub];ring
def shellTest (χ η g:ℝ→ℝ)(s b l:Vec p→ℝ)(x:Vec p):ℝ:=
  χ (s x)*η (b x)*g (l x-s x)
def betaS (χ η g:ℝ→ℝ)(s b l:ℝ):ℝ:=deriv χ s*η b*g (l-s)-χ s*η b*deriv g (l-s)
def betaB (χ η g:ℝ→ℝ)(s b l:ℝ):ℝ:=χ s*deriv η b*g (l-s)
def betaL (χ η g:ℝ→ℝ)(s b l:ℝ):ℝ:=χ s*η b*deriv g (l-s)
theorem test_gradient (χ η g:ℝ→ℝ)(s b l:Vec p→ℝ){x:Vec p}(xs:DifferentiableAt ℝ s x)(xb:DifferentiableAt ℝ b x)(xl:DifferentiableAt ℝ l x)
    (xc:DifferentiableAt ℝ χ (s x))(xe:DifferentiableAt ℝ η (b x))(xg:DifferentiableAt ℝ g (l x-s x)):
    gradient (shellTest χ η g s b l) x=(betaS χ η g (s x) (b x) (l x):ℂ) • gradient s x+
      (betaB χ η g (s x) (b x) (l x):ℂ) • gradient b x+(betaL χ η g (s x) (b x) (l x):ℂ) • gradient l x:=by
  have a:=xc.comp x xs;have c:=xe.comp x xb;have u:=xl.sub xs;have w:=xg.comp x u
  change gradient (((χ∘s)*(η∘b))*(g∘(l-s))) x=_
  rw [grad_mul (a.mul c) w,grad_mul a c,grad_comp xc xs,grad_comp xe xb,grad_comp xg u,grad_sub xl xs]
  funext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,betaS,betaB,betaL,Complex.ofReal_mul,Complex.ofReal_sub,Function.comp_apply,Pi.mul_apply,Pi.sub_apply];ring
theorem pair_test (M:Fin p→Fin p→Vec p→ℂ)(χ η g:ℝ→ℝ)(s b l v:Vec p→ℝ){x:Vec p}
    (xs:DifferentiableAt ℝ s x)(xb:DifferentiableAt ℝ b x)(xl:DifferentiableAt ℝ l x)
    (xc:DifferentiableAt ℝ χ (s x))(xe:DifferentiableAt ℝ η (b x))(xg:DifferentiableAt ℝ g (l x-s x)):
    HermitianPair M (shellTest χ η g s b l) v x=
    betaS χ η g (s x) (b x) (l x)*HermitianPair M s v x+betaB χ η g (s x) (b x) (l x)*HermitianPair M b v x+
    betaL χ η g (s x) (b x) (l x)*HermitianPair M l v x:=by
  simp only [HermitianPair,test_gradient χ η g s b l xs xb xl xc xe xg,row_add_left,row_smul_left,Complex.add_re,Complex.re_ofReal_mul]
end EAC.ResultI.Weighted15.Shell16
end
