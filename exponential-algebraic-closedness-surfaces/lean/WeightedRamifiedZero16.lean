module
public import WeightedWronskianCharge16
public import StrictBranchProduct16
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open Polynomial
theorem local_monomial {c:ℂ}{f:ℂ→ℂ}(hf:AnalyticAt ℂ f c){n:ℕ}(pos:0<n)
    (ord:analyticOrderAt f c=(n:ℕ∞)):
    ∃(a:ℂ)(h:ℂ→ℂ),a≠0 ∧ AnalyticAt ℂ h c ∧ h c=0 ∧ deriv h c=1 ∧ f=ᶠ[𝓝 c] fun z=>a*(h z)^n:=by
  obtain ⟨u,au,nu,fac⟩:=hf.analyticOrderAt_eq_natCast.mp ord
  let v:=fun z=>u z/u c
  have av:AnalyticAt ℂ v c:=au.div analyticAt_const nu
  have vc:v c=1:=div_self nu
  let g:=fun z=>Complex.exp (Complex.log (v z)/(n:ℂ))
  have nc:(n:ℂ)≠0:=by exact_mod_cast pos.ne'
  have ag:AnalyticAt ℂ g c:=((av.clog (vc ▸ Complex.one_mem_slitPlane)).div analyticAt_const nc).cexp
  have gc:g c=1:=by simp [g,vc]
  let h:=fun z=>(z-c)*g z
  have ah:AnalyticAt ℂ h c:=(analyticAt_id.sub analyticAt_const).mul ag
  refine ⟨u c,h,nu,ah,by simp [h],?_,?_⟩
  · change deriv (fun z=>(z-c)*g z) c=_
    rw [deriv_fun_mul (by fun_prop) ag.differentiableAt];simp [gc]
  · filter_upwards [fac,av.continuousAt.eventually_ne (vc.trans_ne one_ne_zero)] with z hz nv
    have root:g z^n=v z:=by
      rw [show g z=Complex.exp (Complex.log (v z)/(n:ℂ)) by rfl,←Complex.exp_nat_mul,
        show (n:ℂ)*(Complex.log (v z)/(n:ℂ))=Complex.log (v z) by field_simp,Complex.exp_log nv]
    rw [hz];simp only [h,mul_pow,root,v,smul_eq_mul];field_simp

theorem near_powers {n:ℕ}(pos:0<n)(ε:ℝ)(ep:0<ε){v:ℂ}(nz:v≠0)(small:‖v‖<ε^n):
    ∃s:Fin n ↪ ℂ, ∀i,‖s i‖<ε ∧ (s i)^n=v:=by
  let P:Polynomial ℂ:=X^n-C v
  have mon:P.Monic:=monic_X_pow_sub_C v pos.ne'
  have deg:P.natDegree=n:=natDegree_X_pow_sub_C
  have reg (y:ℂ)(hy:P.eval y=0):P.derivative.eval y≠0:=by
    have e:y^n=v:=by simpa [P,sub_eq_zero] using hy
    have nz':y≠0:=by intro h;rw [h,zero_pow pos.ne'] at e;exact nz e.symm
    simp [P,derivative_pow,nz',Nat.cast_ne_zero.mpr pos.ne']
  obtain ⟨s,si,rs⟩:=EAC.ResultI.Toric16.Kummer.all_roots_numbered P mon reg
  let eq:=finCongr deg.symm
  refine ⟨⟨s ∘ eq,si.comp eq.injective⟩,fun i=>?_⟩
  have he:(s (eq i))^n=v:=by simpa [P,sub_eq_zero] using rs (eq i)
  change ‖s (eq i)‖<ε ∧ _
  exact ⟨lt_of_pow_lt_pow_left₀ n ep.le (by rw [←norm_pow,he];exact small),he⟩
end EACJensen16
end
