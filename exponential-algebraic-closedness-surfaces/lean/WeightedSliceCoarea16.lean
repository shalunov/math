module
public import WeightedSheetBank15
public import WeightedIntrinsicTruncation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem sheet_count_exact {I X Y:Type*}(f:X→Y)(T:Set X)(p:I→Set X)(sub:∀i,p i⊆T)
    (sep:Pairwise (Disjoint on p))(inj:∀i,InjOn f (p i))(y:Y)
    (hit:∀x∈T,f x=y→∃i,x∈p i):
    (∑'i,((f '' p i).indicator (fun _=>1:Y→ℝ≥0∞)) y)=((T∩f ⁻¹' {y}).encard:ℝ≥0∞):=by
  let J:Set I:={i|y∈f '' p i}
  let K:Set X:=T∩f ⁻¹' {y}
  have ex(i:J):∃x:K,x.val∈p i:=by
    obtain ⟨x,xm,e⟩:=i.property
    exact ⟨⟨x,sub i xm,e⟩,xm⟩
  let a:J→K:=fun i=>(ex i).choose
  have am(i:J):(a i).val∈p i:=(ex i).choose_spec
  have ai:Injective a:=by
    intro i j eq;apply Subtype.ext;by_contra ne
    exact disjoint_left.mp (sep ne) (am i) (eq.symm ▸ am j)
  have onto:Surjective a:=by
    intro x;obtain ⟨i,im⟩:=hit x x.property.1 x.property.2
    let j:J:=⟨i,⟨x.val,im,x.property.2⟩⟩
    refine ⟨j,Subtype.ext (inj i (am j) im ?_)⟩
    exact (show f (a j).val=y from (a j).property.2).trans (show f x.val=y from x.property.2).symm
  change (∑'i,J.indicator (fun _=>1:I→ℝ≥0∞) i)=(K.encard:ℝ≥0∞)
  rw [←tsum_subtype,ENNReal.tsum_set_one];exact congrArg _ (ENat.card_congr (Equiv.ofBijective a ⟨ai,onto⟩))
theorem coarea_plane (f:ℂ→ℂ){Ω T:Set ℂ}(op:IsOpen Ω)(m:MeasurableSet T)(sub:T⊆Ω)(sm:ContDiffOn ℝ 1 f Ω):
    AEMeasurable (fun y=>((T∩f ⁻¹' {y}).encard:ℝ≥0∞)) volume ∧
    (∫⁻z in T,ENNReal.ofReal |(fderiv ℝ f z).det|)=(∫⁻y,((T∩f ⁻¹' {y}).encard:ℝ≥0∞)):=by
  let V:=Ω∩(fun z=>(fderiv ℝ f z).det) ⁻¹' ({0}:Set ℝ)ᶜ
  have vo:IsOpen V:=(ContinuousLinearMap.continuous_det.comp_continuousOn (sm.continuousOn_fderiv_of_isOpen op le_rfl)).isOpen_inter_preimage op isClosed_singleton.isOpen_compl
  let R:=T∩V
  have meas:MeasurableSet R:=m.inter vo.measurableSet
  have reg(z)(zm:z∈T):ContDiffAt ℝ 1 f z:=sm.contDiffAt (op.mem_nhds (sub zm))
  have dz(z)(zm:z∈T):HasFDerivAt f (fderiv ℝ f z) z:=((reg z zm).differentiableAt one_ne_zero).hasFDerivAt
  have loc(z)(zm:z∈R):∃u:Set ℂ,IsOpen u∧z∈u∧InjOn f (R∩u):=by
    let A:ℂ≃L[ℝ]ℂ:=(fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero zm.2.2
    have ha:HasFDerivAt f (A:ℂ→L[ℝ]ℂ) z:=by rw [show (A:ℂ→L[ℝ]ℂ)=fderiv ℝ f z from ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero ..];exact dz z zm.1
    let e:=(reg z zm.1).toOpenPartialHomeomorph f ha one_ne_zero
    exact ⟨e.source,e.open_source,(reg z zm.1).mem_toOpenPartialHomeomorph_source ha one_ne_zero,e.injOn.mono inter_subset_right⟩
  obtain ⟨P,cov,sep,ms,inj⟩:=regular_sheet_partition f R meas loc
  have ps(i):P i⊆R:=cov ▸ subset_iUnion P i
  have der(i z)(zm:z∈P i):HasFDerivWithinAt f (fderiv ℝ f z) (P i) z:=(dz z (ps i zm).1).hasFDerivWithinAt
  have imgs(i):MeasurableSet (f '' P i):=measurable_image_of_fderivWithin (ms i) (der i) (inj i)
  have zero(z)(zm:z∈T\V):(fderiv ℝ f z).det=0:=by by_contra nz;exact zm.2 ⟨sub zm.1,nz⟩
  have null:volume (f '' (T\V))=0:=addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (fun z zm=>(dz z zm.1).hasFDerivWithinAt) zero
  let h:=fun (i:ℕ)(y:ℂ)=>(f '' P i).indicator (fun _=>1:ℂ→ℝ≥0∞) y
  have hm(i):Measurable (h i):=measurable_const.indicator (imgs i)
  have read:∀ᵐy:ℂ,(∑'i,h i y)=((T∩f ⁻¹' {y}).encard:ℝ≥0∞):=by
    filter_upwards [show ∀ᵐy:ℂ,y∉f '' (T\V) from ae_iff.mpr (by simpa only [Classical.not_not,Set.setOf_mem_eq] using null)] with y no
    apply sheet_count_exact f T P (fun i=>(ps i).trans inter_subset_left) sep inj y
    intro z zm eq;have zv:z∈V:=by by_contra n;exact no ⟨z,⟨zm,n⟩,eq⟩
    exact mem_iUnion.mp (show z∈⋃i,P i from cov ▸ (show z∈R from ⟨zm,zv⟩))
  refine ⟨(Measurable.ennreal_tsum hm).aemeasurable.congr read,?_⟩
  have nul:(∫⁻z in T\V,ENNReal.ofReal |(fderiv ℝ f z).det|)=0:=by
    have e:=setLIntegral_congr_fun (μ:=volume) (m.diff vo.measurableSet) (f:=fun z=>ENNReal.ofReal |(fderiv ℝ f z).det|) (g:=fun _=>0) (fun z zm=>by simp [zero z zm])
    simpa using e
  have whole:=lintegral_inter_add_sdiff (μ:=volume) (fun z=>ENNReal.ofReal |(fderiv ℝ f z).det|) T vo.measurableSet
  simp only [nul,add_zero] at whole
  calc _=∫⁻z in R,ENNReal.ofReal |(fderiv ℝ f z).det|:=whole.symm
       _=∑'i,volume (f '' P i):=by rw [cov,lintegral_iUnion ms sep];exact tsum_congr (fun i=>lintegral_abs_det_fderiv_eq_addHaar_image volume (ms i) (der i) (inj i))
       _=∫⁻y,∑'i,h i y:=by rw [lintegral_tsum (fun i=>(hm i).aemeasurable)];exact tsum_congr (fun i=>by simp [h,lintegral_indicator (imgs i)])
       _=_:=lintegral_congr_ae read
end EAC.ResultI.Weighted15.Divisor16
end
