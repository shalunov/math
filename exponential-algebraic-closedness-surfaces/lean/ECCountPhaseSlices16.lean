module
public import ECCountCriticalLevel16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {p k:ℕ}
def angleSlice (f:Vec p→Vec k)(r:Space k):Set (Space k):={b|∃z,AnalyticAt ℂ f z ∧realVector (f z)=r ∧imagVec (f z)=b}
def criticalSlice (f:Vec k→Vec k)(r:Space k):Set (Space k):={b|∃z,AnalyticAt ℂ f z ∧realVector (f z)=r ∧imagVec (f z)=b ∧¬Function.Injective (fderiv ℂ f z)}

theorem lower_null {p k:ℕ}(lt:p<k)(f:Vec p→Vec k)(r:Space k):volume (angleSlice f r)=0:=by
  let g:Vec p→Vec 0:=fun _=>0
  have eq:prescribedImage f g r=angleSlice f r ×ˢ (univ:Set (Space 0)):=by
    ext b;constructor
    · rintro ⟨z,a,_,re,im⟩;exact ⟨⟨z,a,re,congrArg Prod.fst im⟩,mem_univ _⟩
    · rintro ⟨⟨z,a,re,im⟩,_⟩
      exact ⟨z,a,analyticAt_const,re,Prod.ext im (Subsingleton.elim _ _)⟩
  have ach:=holomorphic_tube_null p k 0 lt.le (by omega) f g r
  rw [eq] at ach
  change (volume.prod volume) _=0 at ach;rw [Measure.prod_prod] at ach
  have one:volume (univ:Set (Space 0))=1:=by simpa only [Set.pi_univ,Finset.univ_eq_empty,Finset.prod_empty] using (volume_pi_pi (fun _:Fin 0=>(univ:Set ℝ)))
  rwa [one,mul_one] at ach

theorem angleSlice_measurable (f:Vec p→Vec k)(r:Space k):MeasurableSet (angleSlice f r):=by
  let g:Vec p→Vec 0:=fun _=>0
  have eq:angleSlice f r=(fun z:Space k=>(z,(0:Space 0))) ⁻¹' prescribedImage f g r:=by
    ext b;constructor
    · rintro ⟨z,a,re,im⟩;exact ⟨z,a,analyticAt_const,re,Prod.ext im (Subsingleton.elim _ _)⟩
    · rintro ⟨z,a,_,re,im⟩;exact ⟨z,a,re,congrArg Prod.fst im⟩
  rw [eq];exact (measurable_id.prodMk measurable_const) (prescribed_measurable ..)

theorem critical_measurable (f:Vec k→Vec k)(r:Space k):MeasurableSet (criticalSlice f r):=by
  let O:Set (Vec k):={z|AnalyticAt ℂ f z}
  let _:LocallyCompactSpace O:=(isOpen_analyticAt ℂ f).locallyCompactSpace
  have fc:Continuous (fun z:O=>f z):=continuous_iff_continuousAt.mpr (fun z=>z.property.continuousAt.comp continuous_subtype_val.continuousAt)
  have dc:Continuous (fun z:O=>(fderiv ℂ f z).det):=continuous_iff_continuousAt.mpr (fun z=>ContinuousLinearMap.continuous_det.continuousAt.comp
    (z.property.fderiv.continuousAt.comp continuous_subtype_val.continuousAt))
  let R:Set O:={z|realVector (f z)=r ∧ (fderiv ℂ f z).det=0}
  have cl:IsClosed R:=(isClosed_eq (continuous_pi fun i=>Complex.continuous_re.comp ((continuous_apply i).comp fc)) continuous_const).inter (isClosed_eq dc continuous_const)
  have sc:IsSigmaCompact R:=isSigmaCompact_univ.of_isClosed_subset cl (subset_univ _)
  let b(z:O):Space k:=imagVec (f z)
  have bc:Continuous b:=continuous_pi fun i=>Complex.continuous_im.comp ((continuous_apply i).comp fc)
  have iff (z:Vec k):(fderiv ℂ f z).det=0 ↔¬Function.Injective (fderiv ℂ f z):=by
    change (fderiv ℂ f z).toLinearMap.det=0 ↔¬_
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot];rfl
  have eq:criticalSlice f r=b '' R:=by
    ext t;exact ⟨fun ⟨z,a,re,im,bad⟩=>⟨⟨z,a⟩,⟨re,(iff z).mpr bad⟩,im⟩,fun ⟨z,⟨re,det⟩,im⟩=>⟨z,z.property,re,im,(iff z).mp det⟩⟩
  obtain ⟨C,cmp,cov⟩:=sc.image bc
  rw [eq,←cov];exact MeasurableSet.iUnion (fun j=>(cmp j).isClosed.measurableSet)

theorem pure_sections_iff (s:Set (Space (k+1)))(ms:MeasurableSet s):
    volume s=0 ↔∀ᵐt:ℝ,∀ᵐw:Space k,Fin.cons t w∉s:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (k+1)=>ℝ) 0
  have ep:MeasurePreserving e:=volume_preserving_piFinSuccAbove _ _
  have eq(t:ℝ)(w:Space k):e.symm (t,w)=Fin.cons t w:=by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']
  have m:MeasurableSet {z:ℝ×Space k|e.symm z∉s}:=e.symm.measurable ms.compl
  rw [←ep.symm.map_eq,Measure.map_apply e.symm.measurable ms,←compl_mem_ae_iff]
  change (∀ᵐw:ℝ×Space k,e.symm w∉s) ↔_
  change (∀ᵐw:ℝ×Space k ∂volume.prod volume,e.symm w∉s) ↔_
  rw [Measure.ae_prod_iff_ae_ae m];simp only [eq]
end EAC.ResultI.Phase15
end


