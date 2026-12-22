module
public import StrictPreparedFields16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Cauchy
open Newton
variable {d:ℕ} {f g h:Vec d→ℂ}

theorem mon_nonzero (f:Vec d→ℂ) (hf:IsMonomial f):∀ᶠ t in 𝓝 (0:Vec d),Torus t→f t≠0:=by
  obtain ⟨a,u,au,nu,eq⟩:=hf
  filter_upwards [eq,au.continuousAt.eventually_ne nu] with t e n tor
  rw [e];exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (tor i))) n

theorem mon_mul (hf:IsMonomial f) (hg:IsMonomial g):IsMonomial (fun t=>f t*g t):=by
  obtain ⟨a,u,au,nu,e⟩:=hf;obtain ⟨b,v,av,nv,e'⟩:=hg
  refine ⟨a+b,fun t=>u t*v t,au.mul av,mul_ne_zero nu nv,?_⟩
  filter_upwards [e,e'] with t p q;change f t*g t=monom (a+b) t*(u t*v t)
  rw [p,q];simp only [monom,Pi.add_apply,pow_add,Finset.prod_mul_distrib];ring

theorem mon_factor (af:AnalyticAt ℂ f 0) (ag:AnalyticAt ℂ g 0) (mh:IsMonomial h)
    (eq:∀ᶠ z in 𝓝 0,f z*g z=h z):IsMonomial f:=by
  obtain ⟨a,u,au,nu,m⟩:=mh
  apply (factors a af (ag.div au nu) ?_).1
  filter_upwards [m,eq,au.continuousAt.eventually_ne nu] with z e p n
  change f z*(g z/u z)=monom a z
  rw [←mul_div_assoc,p,e];field_simp

/-- Extract the signed integer orders for actual fraction coordinates. -/
theorem mon_div (hf:IsMonomial f) (hg:IsMonomial g) :
    ∃a:Row d,∃u:Vec d→ℂ,AnalyticAt ℂ u 0 ∧ u 0≠0 ∧
      ∀ᶠ t in 𝓝 (0:Vec d),Torus t→f t/g t=u t*chi a t := by
  obtain ⟨a,u,au,nu,e⟩:=hf;obtain ⟨b,v,av,nv,e'⟩:=hg
  refine ⟨fun i=>(a i:ℤ)-b i,fun t=>u t/v t,au.div av nv,div_ne_zero nu nv,?_⟩
  filter_upwards [e,e'] with t p q tor
  rw [p,q]
  simp only [chi,zpow_sub₀ (tor _),zpow_natCast,Finset.prod_div_distrib,monom]
  ring

end EAC.ResultI.Toric16.Cauchy
end
