module
public import WeightedAlgebraicStrip15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Function ENNReal NNReal
namespace EAC.ResultI.Weighted15

/-- A disjoint regular sheet bank with the exact integral as the sum of its
target volumes. Designed for global summation across a countable atlas. -/
theorem jacobian_target_sheets {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ:Measure X) [μ.IsAddHaarMeasure]
    (f:X→X) (Ω s:Set X) (os:IsOpen Ω) (ms:MeasurableSet s) (sub:s⊆Ω)
    (smooth:ContDiffOn ℝ 1 f Ω):
    ∃p:ℕ→Set X,(∀i,p i⊆s) ∧ Pairwise (Disjoint on p) ∧
      (∀i,MeasurableSet (f '' p i)) ∧
      (∫⁻x in s,ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ)=∑'i,μ (f '' p i) := by
  classical
  let V:=Ω∩(fun x=>(fderiv ℝ f x).det) ⁻¹' ({0}:Set ℝ)ᶜ
  let r:=s∩V
  have ov:IsOpen V:=(ContinuousLinearMap.continuous_det.comp_continuousOn
    (smooth.continuousOn_fderiv_of_isOpen os le_rfl)).isOpen_inter_preimage os isClosed_singleton.isOpen_compl
  have mr:MeasurableSet r:=ms.inter ov.measurableSet
  have sx (x) (hx:x∈r):ContDiffAt ℝ 1 f x:=smooth.contDiffAt (os.mem_nhds (sub hx.1))
  have der (x) (hx:x∈r):HasFDerivAt f (fderiv ℝ f x) x:=((sx x hx).differentiableAt one_ne_zero).hasFDerivAt
  have loc (x) (hx:x∈r):∃u:Set X,IsOpen u ∧ x∈u ∧ InjOn f (r∩u):=by
    have ne:(fderiv ℝ f x).det≠0:=hx.2.2
    let A: X ≃L[ℝ] X:=(fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero ne
    have hA:HasFDerivAt f (A:X→L[ℝ]X) x:=by
      rw [show (A:X→L[ℝ]X)=fderiv ℝ f x from ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero ..];exact der x hx
    let e:=(sx x hx).toOpenPartialHomeomorph f hA one_ne_zero
    exact ⟨e.source,e.open_source,(sx x hx).mem_toOpenPartialHomeomorph_source hA one_ne_zero,e.injOn.mono inter_subset_right⟩
  obtain ⟨p,cov,sep,mes,inj⟩:=regular_sheet_partition f r mr loc
  have sr i:p i⊆r:=by rw [cov];exact Set.subset_iUnion ..
  have dr i (x) (hx:x∈p i):HasFDerivWithinAt f (fderiv ℝ f x) (p i) x:=(der x (sr i hx)).hasFDerivWithinAt
  refine ⟨p,fun i=>(sr i).trans inter_subset_left,sep,fun i=>measurable_image_of_fderivWithin (mes i) (dr i) (inj i),?_⟩
  let J:=fun x=>ENNReal.ofReal |(fderiv ℝ f x).det|
  have zero:(∫⁻x in s\V,J x ∂μ)=0:=by
    calc _=∫⁻_ in s\V,(0:ℝ≥0∞) ∂μ:=by
           apply setLIntegral_congr_fun (ms.diff ov.measurableSet)
           intro x hx;have det:(fderiv ℝ f x).det=0:=by by_contra ne;exact hx.2 ⟨sub hx.1,ne⟩
           simp [J,det]
         _=0:=by simp
  have eq:=lintegral_inter_add_sdiff (μ:=μ) J s ov.measurableSet
  rw [zero,add_zero] at eq
  calc
    _ = ∫⁻ x in r,J x ∂μ:=eq.symm
    _ = ∑'i,∫⁻x in p i,J x ∂μ:=by rw [cov,lintegral_iUnion mes sep]
    _ = _:=tsum_congr fun i=>lintegral_abs_det_fderiv_eq_addHaar_image μ (mes i) (dr i) (inj i)
end EAC.ResultI.Weighted15
end
