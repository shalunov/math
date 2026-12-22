module
public import WeightedSheetArea15
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Function ENNReal NNReal
namespace EAC.ResultI.Weighted15

theorem regular_sheet_partition {X Y:Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f:X→Y) (s:Set X) (ms:MeasurableSet s)
    (loc:∀x∈s,∃u:Set X,IsOpen u ∧ x∈u ∧ InjOn f (s∩u)):
    ∃p:ℕ→Set X,s=⋃i,p i ∧ Pairwise (Disjoint on p) ∧ (∀i,MeasurableSet (p i)) ∧ ∀i,InjOn f (p i) := by
  classical
  choose u op mem inj using fun x:s=>loc x x.property
  obtain ⟨T,tc,cov⟩:=isOpen_iUnion_countable u op
  rcases T.eq_empty_or_nonempty with emp|non
  · have se:s=∅:=eq_empty_iff_forall_notMem.mpr fun x hx=>by
      have a:x∈⋃i,u i:=mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
      rw [←cov,emp] at a;simp at a
    exact ⟨fun _=>∅,by simp [se],fun _ _ _=>disjoint_empty _,fun _=>MeasurableSet.empty,fun _=>Set.injOn_empty f⟩
  · obtain ⟨e,eq⟩:=tc.exists_eq_range non
    let v:ℕ→Set X:=fun i=>u (e i)
    have cover:s⊆⋃i,v i:=by
      intro x hx
      have a:x∈⋃i,u i:=mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
      rw [←cov,eq] at a
      simpa only [Set.biUnion_range] using a
    let p:ℕ→Set X:=fun i=>s∩disjointed v i
    refine ⟨p,?_,pairwise_disjoint_mono (disjoint_disjointed v) (fun _=>inter_subset_right),?_,?_⟩
    · change s=⋃i,s∩disjointed v i
      rw [←inter_iUnion,iUnion_disjointed,inter_eq_left.mpr cover]
    · intro i;exact ms.inter (MeasurableSet.disjointed (fun j=>(op (e j)).measurableSet) i)
    · intro i;exact (inj (e i)).mono (inter_subset_inter_right _ (disjointed_subset _ _))

/-- Finite-sheet area formula upper bound for an actual C¹ map on any open chart.
Critical points require no hypothesis, and exceptional target fibers may be infinite
on a target-null set. There is no assumed measurable/Lipschitz partition. -/
theorem finite_sheet_area {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ:Measure X) [μ.IsAddHaarMeasure]
    (f:X→X) (Ω s b:Set X) (os:IsOpen Ω) (ms:MeasurableSet s) (sub:s⊆Ω) (mb:MeasurableSet b)
    (smooth:ContDiffOn ℝ 1 f Ω) (fb:MapsTo f s b) (D:ℕ)
    (fib:∀ᵐ y ∂μ,(s∩f ⁻¹' {y}).encard≤D):
    (∫⁻x in s,ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) ≤ D*μ b:=by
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
  have deg:∀ᵐ y ∂μ,(r∩f ⁻¹' {y}).encard≤D:=fib.mono fun y h=>
    (Set.encard_mono (Set.inter_subset_inter_left _ (show r⊆s from inter_subset_left))).trans h
  have reg:=area_of_sheet_partition μ f (fderiv ℝ f) r b mb (fun x hx=>(der x hx).hasFDerivWithinAt) (fun x hx=>fb hx.1)
    p cov sep mes inj D deg
  let J:=fun x=>ENNReal.ofReal |(fderiv ℝ f x).det|
  have zero:(∫⁻x in s\V,J x ∂μ)=0:=by
    calc _=∫⁻_ in s\V,(0:ℝ≥0∞) ∂μ:=by
           apply setLIntegral_congr_fun (ms.diff ov.measurableSet)
           intro x hx;have det:(fderiv ℝ f x).det=0:=by by_contra ne;exact hx.2 ⟨sub hx.1,ne⟩
           simp [J,det]
         _=0:=by simp
  have eq:=lintegral_inter_add_sdiff (μ:=μ) J s ov.measurableSet
  rw [zero,add_zero] at eq
  exact eq ▸ reg
end EAC.ResultI.Weighted15
end
