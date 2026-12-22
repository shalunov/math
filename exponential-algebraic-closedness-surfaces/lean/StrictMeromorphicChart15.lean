module
public import StrictHolomorphicDomain15
public import StrictFractionDerivation15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone.Freeze15.Hol
variable {d:ℕ} (p:Vec d)
abbrev M:=FractionRing (R p)
def ofHol (f:Vec d→ℂ) (af:AnalyticAt ℂ f p):M p:=algebraMap (R p) (M p) (germ p f af)
theorem eq_ofHol {f g:Vec d→ℂ} {af:AnalyticAt ℂ f p} {ag:AnalyticAt ℂ g p} :
    ofHol p f af=ofHol p g ag ↔ f=ᶠ[𝓝 p]g:=
  (IsFractionRing.injective (R p) (M p)).eq_iff.trans (eq_germ p)

def δ (v:Vec d):Derivation ℂ (M p) (M p):=Classical.choose (fraction_derivation (F:=M p) (D p v))
theorem δ_germ (v:Vec d) {f:Vec d→ℂ} (af:AnalyticAt ℂ f p):
    δ p v (ofHol p f af)=ofHol p (part v f) (apart p v af):=Classical.choose_spec (fraction_derivation (F:=M p) (D p v)) _
theorem exp_ne_zero {f:Vec d→ℂ} (af:AnalyticAt ℂ f p):ofHol p (fun x=>Complex.exp (f x)) af.cexp≠0:=by
  intro he
  have zero:ofHol p (fun _=>0) analyticAt_const=0:=map_zero (algebraMap (R p) (M p))
  rw [←zero] at he
  exact Complex.exp_ne_zero _ ((eq_ofHol p).mp he).eq_of_nhds
theorem exp_partial (v:Vec d) {f:Vec d→ℂ} (af:AnalyticAt ℂ f p):
    δ p v (ofHol p (fun x=>Complex.exp (f x)) af.cexp)=ofHol p (fun x=>Complex.exp (f x)) af.cexp*δ p v (ofHol p f af):=by
  rw [δ_germ,δ_germ]
  unfold ofHol;rw [←map_mul]
  apply congrArg; apply Subtype.ext
  apply (eq_raw p (f:=part v (fun x=>Complex.exp (f x))) (g:=fun x=>Complex.exp (f x)*part v f x)).mpr
  filter_upwards [af.eventually_analyticAt] with x ax
  simp only [part,ax.differentiableAt.hasFDerivAt.cexp.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
def coor (i:Fin d):M p:=ofHol p (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) i) ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) i).analyticAt _)
theorem δ_coor (i j:Fin d):δ p (axis i) (coor p j)=if i=j then 1 else 0:=by
  rw [coor,δ_germ]
  have h:part (axis i) (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) j)=(fun _=>if i=j then 1 else 0):=by
    funext x
    rw [part,(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) j).hasFDerivAt.fderiv]
    simp [axis,Pi.single_apply,eq_comm]
  by_cases e:i=j
  · simp only [if_pos e] at h ⊢
    rw [←map_one (algebraMap (R p) (M p))]
    exact (eq_ofHol p (g:=fun _=>1) (ag:=analyticAt_const)).mpr (.of_forall (congrFun h))
  · simp only [if_neg e] at h ⊢
    rw [←map_zero (algebraMap (R p) (M p))]
    exact (eq_ofHol p (g:=fun _=>0) (ag:=analyticAt_const)).mpr (.of_forall (congrFun h))

end EAC.ResultI.StrictCone.Freeze15.Hol
end
