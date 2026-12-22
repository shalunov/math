module
public import WeightedPhysicalBadNet16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:Plane→ℂ}{p:Plane}
def coordL (j:Bool):Plane→L[ℂ]ℂ:=if j then ContinuousLinearMap.snd ℂ ℂ ℂ else ContinuousLinearMap.fst ℂ ℂ ℂ
theorem coordinate_germ {q:Plane}(sm:smoothGerm F q):
    ∃j:Bool,∃g:ℂ→Plane,g (coordL j q)=q ∧AnalyticAt ℂ g (coordL j q) ∧
    (∀ᶠz in 𝓝 (coordL j q),F (g z)=0 ∧coordL j (g z)=z) ∧∀ᶠy in 𝓝 q,F y=0→g (coordL j y)=y:=by
  obtain ⟨φ,τ,ctr,af,at',reads,back⟩:=sm
  let c:=τ q
  have tr:AnalyticAt ℂ τ (φ c):=ctr ▸ at'
  have td:HasDerivAt (τ ∘ φ) ((fderiv ℂ τ (φ c)) (deriv φ c)) c:=tr.differentiableAt.hasFDerivAt.comp_hasDerivAt c af.differentiableAt.hasDerivAt
  have inv:(τ∘φ)=ᶠ[𝓝 c] id:=reads.mono fun _ h=>h.2
  have dn:deriv φ c≠0:=by
    intro e;have v:=td.deriv;rw [inv.deriv_eq,deriv_id',e,map_zero] at v;norm_num at v
  have someJ:∃j:Bool,coordL j (deriv φ c)≠0:=by
    by_contra! no;apply dn;exact Prod.ext (no false) (no true)
  obtain ⟨j,jgood⟩:=someJ
  let f:ℂ→ℂ:=coordL j∘φ
  have fa:AnalyticAt ℂ f c:=((coordL j).analyticAt (φ c)).comp af
  have df:deriv f c≠0:=((coordL j).hasFDerivAt.comp_hasDerivAt c af.differentiableAt.hasDerivAt).deriv ▸ jgood
  let h:=fa.hasStrictDerivAt.localInverse f _ c df
  have lf:∀ᶠu in 𝓝 c,h (f u)=u:=fa.hasStrictDerivAt.eventually_left_inverse df
  have rt:∀ᶠv in 𝓝 (f c),f (h v)=v:=fa.hasStrictDerivAt.eventually_right_inverse df
  have qid:f c=coordL j q:=congrArg (coordL j) ctr
  have ac:AnalyticAt ℂ h (f c):=fa.analyticAt_localInverse df
  refine ⟨j,φ ∘ h,?_,?_,?_,?_⟩
  · rw [←qid,comp_apply,lf.self_of_nhds];exact ctr
  · rw [←qid];exact af.comp_of_eq ac lf.self_of_nhds
  · rw [←qid];have ht:Tendsto h (𝓝 (f c)) (𝓝 c):=by simpa only [lf.self_of_nhds] using ac.continuousAt.tendsto
    filter_upwards [rt,ht.eventually reads] with v right rr;exact ⟨rr.1,right⟩
  · filter_upwards [back,at'.continuousAt.tendsto.eventually lf] with y yr ry;intro fy;have eq:=yr fy
    change φ (h (coordL j y))=y
    have cY:f (τ y)=coordL j y:=congrArg (coordL j) eq
    rw [←cY,ry,eq]
theorem coord_patch_at {q:Plane}(sm:smoothGerm F q):∃C:CurvePatch F,q∈C.O∧∃j:Bool,C.τ=coordL j:=by
  obtain ⟨j,φ,ctr,pa,go,back⟩:=coordinate_germ sm
  let τ:Plane→ℂ:=coordL j;have ta:AnalyticAt ℂ τ q:=(coordL j).analyticAt q
  let D:=interior {z|AnalyticAt ℂ φ z ∧ F (φ z)=0 ∧ τ (φ z)=z}
  have d:τ q∈D:=mem_interior_iff_mem_nhds.mpr (pa.eventually_analyticAt.and go)
  let O:=interior {y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y) ∧τ y∈D}
  have o:q∈O:=mem_interior_iff_mem_nhds.mpr (ta.eventually_analyticAt.and (back.and (ta.continuousAt.eventually (isOpen_interior.mem_nhds d))))
  exact ⟨⟨φ,τ,D,O,isOpen_interior,isOpen_interior,fun _ h=>(interior_subset (s:={z|AnalyticAt ℂ φ z ∧ F (φ z)=0 ∧ τ (φ z)=z}) h).1,
    fun _ h=>(interior_subset (s:={y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y)∧τ y∈D}) h).1,
    fun _ h=>(interior_subset (s:={z|AnalyticAt ℂ φ z ∧ F (φ z)=0 ∧ τ (φ z)=z}) h).2,
    fun _ h=>(interior_subset (s:={y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y)∧τ y∈D}) h).2.2,
    fun _ h=>(interior_subset (s:={y|AnalyticAt ℂ τ y ∧(F y=0→φ (τ y)=y)∧τ y∈D}) h).2.1⟩,o,j,rfl⟩
end EAC.ResultI.Weighted15.Divisor16
end
