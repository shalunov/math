module
public import StrictChartDerivations15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone.Freeze15.Hol
variable {d:ℕ} (p:Vec d)
abbrev Raw:=Germ (𝓝 p) ℂ
def raw (f:Vec d→ℂ):Raw p:=Germ.ofFun f
theorem eq_raw {f g:Vec d→ℂ}:raw p f=raw p g ↔ f=ᶠ[𝓝 p]g:=Germ.coe_eq

def ringAt:Subring (Raw p) where
  carrier:={x|∃f:Vec d→ℂ,AnalyticAt ℂ f p ∧ raw p f=x}
  zero_mem':=⟨_,analyticAt_const,rfl⟩
  one_mem':=⟨_,analyticAt_const,rfl⟩
  neg_mem':=by rintro _ ⟨f,af,rfl⟩;exact ⟨_,af.neg,rfl⟩
  add_mem':=by rintro _ _ ⟨f,af,rfl⟩ ⟨g,ag,rfl⟩;exact ⟨_,af.add ag,rfl⟩
  mul_mem':=by rintro _ _ ⟨f,af,rfl⟩ ⟨g,ag,rfl⟩;exact ⟨_,af.mul ag,rfl⟩

abbrev R:=↥(ringAt p)
def germ (f:Vec d→ℂ) (af:AnalyticAt ℂ f p):R p:=⟨raw p f,f,af,rfl⟩
theorem repr (a:R p):∃f:Vec d→ℂ,∃af:AnalyticAt ℂ f p,a=germ p f af:=by
  obtain ⟨f,af,e⟩:=a.property;exact ⟨f,af,Subtype.ext e.symm⟩
theorem eq_germ {f g:Vec d→ℂ} {af:AnalyticAt ℂ f p} {ag:AnalyticAt ℂ g p}:
    germ p f af=germ p g ag ↔ f=ᶠ[𝓝 p]g:=Subtype.ext_iff.trans (eq_raw p)
instance : NoZeroDivisors (R p) where
  eq_zero_or_eq_zero_of_mul_eq_zero:=by
    intro a b h
    obtain ⟨f,af,rfl⟩:=repr p a;obtain ⟨g,ag,rfl⟩:=repr p b
    by_contra! n
    exact germ_domain f g p af ag (fun e=>n.1 (Subtype.ext ((eq_raw p).mpr e)))
      (fun e=>n.2 (Subtype.ext ((eq_raw p).mpr e))) ((eq_raw p).mp (congrArg Subtype.val h))
instance : IsDomain (R p):=NoZeroDivisors.to_isDomain _
def constHom:ℂ→+*R p where
  toFun:=fun c=>germ p (fun _=>c) analyticAt_const
  map_zero':=rfl
  map_one':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
instance : Algebra ℂ (R p):=(constHom p).toAlgebra

def part (v:Vec d) (f:Vec d→ℂ) (x:Vec d):ℂ:=fderiv ℂ f x v
theorem apart (v:Vec d) {f:Vec d→ℂ} (af:AnalyticAt ℂ f p):AnalyticAt ℂ (part v f) p:=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp af.fderiv

def rawD (v:Vec d) (a:Raw p):Raw p:=Germ.liftOn a (fun f=>raw p (part v f)) (fun f g e=>(eq_raw p).mpr
  ((e.fderiv (𝕜:=ℂ)).mono fun x h=>congrArg (fun L:Vec d→L[ℂ]ℂ=>L v) h))
def diff (v:Vec d) (a:R p):R p:=⟨rawD p v a.val,by
  obtain ⟨f,af,e⟩:=a.property;exact ⟨_,apart p v af,congrArg (rawD p v) e⟩⟩
theorem diff_germ (v:Vec d) {f:Vec d→ℂ} (af:AnalyticAt ℂ f p):diff p v (germ p f af)=germ p (part v f) (apart p v af):=rfl
theorem diff_add (v:Vec d) (a b:R p):diff p v (a+b)=diff p v a+diff p v b:=by
  obtain ⟨f,af,rfl⟩:=repr p a;obtain ⟨g,ag,rfl⟩:=repr p b
  apply Subtype.ext
  apply (eq_raw p (f:=part v (f+g)) (g:=fun x=>part v f x + part v g x)).mpr
  filter_upwards [af.eventually_analyticAt,ag.eventually_analyticAt] with x fx gx
  simp [part,fderiv_add fx.differentiableAt gx.differentiableAt]
theorem diff_mul (v:Vec d) (a b:R p):diff p v (a*b)=a*diff p v b+b*diff p v a:=by
  obtain ⟨f,af,rfl⟩:=repr p a;obtain ⟨g,ag,rfl⟩:=repr p b
  apply Subtype.ext
  apply (eq_raw p (f:=part v (f*g)) (g:=fun x=>f x*part v g x + g x*part v f x)).mpr
  filter_upwards [af.eventually_analyticAt,ag.eventually_analyticAt] with x fx gx
  simp [part,fderiv_mul fx.differentiableAt gx.differentiableAt,smul_eq_mul]
theorem diff_const (v:Vec d) (c:ℂ):diff p v (algebraMap ℂ (R p) c)=0:=by
  apply Subtype.ext;apply (eq_raw p (f:=part v (fun _=>c)) (g:=fun _=>0)).mpr
  exact .of_forall (fun x=>by simp [part])
def D (v:Vec d):Derivation ℂ (R p) (R p):=Derivation.mk'
  {toFun:=diff p v,map_add':=diff_add p v,map_smul':=by
    intro c a;change diff p v (c • a)=c • diff p v a
    rw [Algebra.smul_def,Algebra.smul_def,diff_mul,diff_const,mul_zero,add_zero]}
  (fun a b=>diff_mul p v a b)

end EAC.ResultI.StrictCone.Freeze15.Hol
end
