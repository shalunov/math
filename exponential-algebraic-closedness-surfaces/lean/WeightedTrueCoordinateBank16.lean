module
public import WeightedTrueCoordinatePatch16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory TopologicalSpace
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem coordinate_patch_bank {F:PhysPlane→ℂ}{S:Set PhysPlane}(ms:MeasurableSet S)(root:∀q∈S,F q=0)
    (smooth:∀q∈S,smoothGerm F q):∃B:PatchBank F S,∀i,∀q∈B.P i,∃j:Bool,(B.C i).τ=coordL j:=by
  rcases S.eq_empty_or_nonempty with rfl|nz
  · exact ⟨⟨fun _=>emptyPatch F,fun _=>∅,fun _=>MeasurableSet.empty,fun _=>empty_subset _,fun _ _ _=>by simp,by simp,root⟩,by simp⟩
  choose A member sel using fun x:S=>coord_patch_at (smooth x x.property)
  obtain ⟨T,tc,cov⟩:=isOpen_iUnion_countable (fun x:S=>(A x).O) (fun x=>(A x).oo)
  have nn:T.Nonempty:=by
    by_contra! no;obtain ⟨x,hx⟩:=nz
    have hit:x∈⋃i,(A i).O:=mem_iUnion.mpr ⟨⟨x,hx⟩,member _⟩
    rw [←cov,no] at hit;simp at hit
  obtain ⟨f,ran⟩:=tc.exists_eq_range nn
  let C:=fun j=>A (f j);let V:=fun j=>(C j).O
  have cover:S⊆⋃j,V j:=by intro x hx;have h:x∈⋃i,(A i).O:=mem_iUnion.mpr ⟨⟨x,hx⟩,member _⟩;rw [←cov,ran] at h;simpa only [biUnion_range] using h
  let P:=fun j=>S∩disjointed V j
  refine ⟨⟨C,P,fun j=>ms.inter (MeasurableSet.disjointed (fun i=>(C i).oo.measurableSet) j),
    fun j=>inter_subset_right.trans (disjointed_subset V j),fun i j ne=>(disjoint_disjointed V ne).mono inter_subset_right inter_subset_right,?_,root⟩,?_⟩
  · change (⋃j,S∩disjointed V j)=S
    rw [←inter_iUnion,iUnion_disjointed,inter_eq_left.mpr cover]
  · intro i _ _;exact sel (f i)
theorem canonical_coord_bank {U:Set Plane}{F:Plane→ℂ}(op:IsOpen U)(an:AnalyticOnNhd ℂ F U):
    ∃B:PatchBank F (regularCurve F U),∀i,∀q∈B.P i,∃j:Bool,(B.C i).τ=coordL j:=by
  let B:PatchBank F (regularCurve F U):=(regular_bank op an).some
  have meas:MeasurableSet (regularCurve F U):=B.total ▸ MeasurableSet.iUnion B.measurable
  exact coordinate_patch_bank meas (fun _ h=>h.2.1) (fun _ h=>h.2.2)
end EAC.ResultI.Weighted15.Divisor16
end
