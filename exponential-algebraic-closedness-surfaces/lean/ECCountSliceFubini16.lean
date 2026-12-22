module
public import ECCountHypersurfaceAtlas16
public import WeightedPolynomialNull15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {p k l:ℕ}
def imagVec (z:Vec k):Space k:=fun i=>(z i).im
def prescribedImage (f:Vec p→Vec k)(g:Vec p→Vec l)(r:Space k):Set (Space k × Space l):=
  {b|∃z:Vec p,AnalyticAt ℂ f z ∧AnalyticAt ℂ g z ∧realVector (f z)=r ∧(imagVec (f z),imagVec (g z))=b}

theorem prescribed_measurable (f:Vec p→Vec k)(g:Vec p→Vec l)(r:Space k):MeasurableSet (prescribedImage f g r):=by
  let O:Set (Vec p):={z|AnalyticAt ℂ f z ∧AnalyticAt ℂ g z}
  have op:IsOpen O:=(isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ g)
  let _:LocallyCompactSpace O:=op.locallyCompactSpace
  have fc:Continuous (fun z:O=>f z):=continuous_iff_continuousAt.mpr (fun z=>z.property.1.continuousAt.comp continuous_subtype_val.continuousAt)
  have gc:Continuous (fun z:O=>g z):=continuous_iff_continuousAt.mpr (fun z=>z.property.2.continuousAt.comp continuous_subtype_val.continuousAt)
  let R:Set O:={z|realVector (f z)=r}
  have closed:IsClosed R:=isClosed_eq (continuous_pi fun i=>Complex.continuous_re.comp ((continuous_apply i).comp fc)) continuous_const
  have sc:IsSigmaCompact R:=isSigmaCompact_univ.of_isClosed_subset closed (subset_univ _)
  let ev(z:O):Space k × Space l:=(imagVec (f z),imagVec (g z))
  have cont:Continuous ev:=(continuous_pi (fun i=>Complex.continuous_im.comp ((continuous_apply i).comp fc))).prodMk
      (continuous_pi fun i=>Complex.continuous_im.comp ((continuous_apply i).comp gc))
  have eq:prescribedImage f g r=ev '' R:=by
    ext b
    exact ⟨fun ⟨z,af,ag,re,eb⟩=>⟨⟨z,af,ag⟩,re,eb⟩,fun ⟨z,zr,zb⟩=>⟨z,z.property.1,z.property.2,zr,zb⟩⟩
  obtain ⟨C,cmp,cov⟩:=sc.image cont
  rw [eq,←cov];exact MeasurableSet.iUnion (fun j=>(cmp j).isClosed.measurableSet)

theorem countable_constant_values (h:Vec p→ℂ):{c:ℂ|∃x:Vec p,h=ᶠ[𝓝 x] fun _=>c}.Countable:=by
  obtain ⟨v,ds⟩:=TopologicalSpace.exists_dense_seq (Vec p)
  apply (countable_range (fun j=>h (v j))).mono
  rintro c ⟨x,e⟩
  obtain ⟨w,hw,j,rfl⟩:=mem_closure_iff_nhds.mp (ds x) _ e
  exact ⟨j,hw⟩

theorem volume_cons_sections (S:Set (Space (k+1) × Space l))(ms:MeasurableSet S)
    (null:∀ᵐt:ℝ,∀ᵐw:Space k × Space l,(Fin.cons t w.1,w.2)∉S):volume S=0:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>ℝ) 0
  have ep:MeasurePreserving e:=volume_preserving_piFinSuccAbove _ _
  let h₁:=e.prodCongr (MeasurableEquiv.refl (Space l))
  let h₂:((ℝ × Space k) × Space l) ≃ᵐ (ℝ × (Space k × Space l)):=MeasurableEquiv.prodAssoc
  have h₁p:MeasurePreserving h₁:=ep.prod (MeasurePreserving.id (μ:=volume))
  have h₂p:MeasurePreserving h₂:=volume_preserving_prodAssoc
  let h:=h₁.trans h₂
  have hp:MeasurePreserving h:=h₂p.comp h₁p
  have value(t:ℝ)(w:Space k × Space l):h.symm (t,w)=(Fin.cons t w.1,w.2):=by
    refine Prod.ext ?_ rfl
    change e.symm (t,w.1)=Fin.cons t w.1
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']
  have me:MeasurableSet {z:ℝ×(Space k × Space l)|h.symm z∉S}:=h.symm.measurable ms.compl
  have ae:∀ᵐz:ℝ×(Space k × Space l),h.symm z∉S:=(Measure.ae_prod_iff_ae_ae me).mpr
    (null.mono fun t good=>good.mono fun w hw=>value t w ▸ hw)
  have want:∀ᵐz:Space (k+1) × Space l,z∉S:=by
    rw [←hp.symm.map_eq,ae_map_iff hp.symm.measurable.aemeasurable ms.compl]
    exact ae
  simpa only [not_not,ofPred_mem_eq] using ae_iff.mp want
end EAC.ResultI.Phase15
end



