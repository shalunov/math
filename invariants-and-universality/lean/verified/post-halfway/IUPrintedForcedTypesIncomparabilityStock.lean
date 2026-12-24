import IUPrintedTapeIncomparabilityStock
import IUPrintedForcedTypesCutVectorStock
import IUPrintedPairCanonicalTypeBorelStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology MeasureTheory Ordinal Order
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

private theorem printedCantor_perfect : PerfectSpace (ℕ→Bool) := by
  refine ⟨preperfect_iff_nhds.mpr ?_⟩
  intro x _ U hU
  obtain ⟨V,hVU,oV,hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨F,C,hC,hsub⟩ := isOpen_pi_iff.mp oV x hx
  obtain ⟨i,hi⟩ := F.exists_notMem
  let y := Function.update x i (!(x i))
  have hY : y∈V := by
    apply hsub
    intro j hj
    have ne : j≠i := fun e=>hi (e ▸ (show j∈F from hj))
    simpa only [y,Function.update_of_ne ne] using (hC j hj).2
  exact ⟨y,⟨hVU hY,mem_univ _⟩,fun e=>(Bool.not_eq_self (x i)).mp
    (by simpa only [y,Function.update_self] using congrFun e i)⟩

private theorem printedRange_eq_iff {A : Type*} (x y : ℕ→A) :
    range x=range y ↔ (∀ i,∃ j,x i=y j) ∧ (∀ j,∃ i,x i=y j) := by
  constructor
  · intro e
    exact ⟨fun i=>by
      obtain ⟨j,hj⟩ : x i∈range y := e ▸ mem_range_self i
      exact ⟨j,hj.symm⟩,fun j=>(show y j∈range x from e.symm ▸ mem_range_self j)⟩
  · rintro ⟨a,b⟩
    exact Subset.antisymm (by rintro _ ⟨i,rfl⟩; obtain ⟨j,hj⟩:=a i; exact ⟨j,hj.symm⟩)
      (by rintro _ ⟨j,rfl⟩; exact b j)

/-- The actual incomparable symbol at every active rank of the cut
vector, by independent finite-block category, not by a pinning axiom. -/
theorem printedForcedTypes_incomparable_at_active {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a))
    (F : ActualDiagram M→ActualDiagram N) (mF : Measurable F)
    (J : PrintedUnitCutChain a b)
    (read : ∀ r x y,ActualPrefix N r.1 (F x) (F y) ↔ ActualPrefix M (J.cut r) x y)
    (r : J.Active) :
    ∃ x y : ActualDiagram M,
      ActualPrefix N r.1.1 (F x) (F y) ∧
      ¬rosterEq (printedDiagramSpec N.schedule) (F x) (F y) r.1 ∧
      printedPairOriginalType (printedDiagramSpec N.schedule) r.1 (F x) (F y)=.incomparable := by
  let D := printedDiagramSpec M.schedule
  let E := printedDiagramSpec N.schedule
  let s := J.cut (printedBeforeLevel r.1)
  have eSuc : J.cut (printedAfterLevel r.1)=s+1 := (J.unitStep r.1).antisymm (by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt r.2)
  have hb : s+1≤b := eSuc ▸ (J.monotone (show printedAfterLevel r.1≤printedLastLevel a
    from (printedAfterLevel r.1).2)).trans_eq J.atTop
  let x₀ := globallyDistinctDiagram D
  have hAnch : goodAnchoring D s x₀ :=
    goodAnchoring_of_distinctRawPrefix M.L hc D x₀ (fun r' _ => distinctEntry_injective (D.shape r'))
  have R := (M.interval s (s+1) x₀ hAnch (lt_add_one s) hb).1
  have e : FS M.L ((s+1)-s)=Jump Cantor := by
    rw [Ordinal.add_sub_cancel,←zero_add (1 : Ordinal.{u}),fs_add_one,fs_zero]
  rw [e] at R
  obtain ⟨G,mG,hG,_⟩ := R
  let Y (p : ℕ→ℕ→Bool) := F (G p).1
  have mY : Measurable Y := mF.comp mG.subtype_coe
  have hLow (p q : ℕ→ℕ→Bool) : ActualPrefix N r.1.1 (Y p) (Y q) :=
    (read (printedBeforeLevel r.1) (G p).1 (G q).1).mpr (M.zero s x₀ (G p) (G q))
  have hUp (p q : ℕ→ℕ→Bool) : ActualPrefix N (r.1.1+1) (Y p) (Y q) ↔ range p=range q := by
    have H := read (printedAfterLevel r.1) (G p).1 (G q).1
    rw [eSuc] at H
    exact H.trans ((hG p q).symm.trans (printedRange_eq_iff p q).symm)
  have hR (p q : ℕ→ℕ→Bool) :
      rosterEq E (Y p) (Y q) r.1 ↔ ActualPrefix N (r.1.1+1) (Y p) (Y q) := by
    constructor
    · intro hr t ht
      by_cases h : t=r.1
      · exact h.symm ▸ hr
      · exact hLow p q t (lt_of_le_of_ne (lt_add_one_iff.mp ht) (fun e=>h (Subtype.ext e)))
    · intro h; exact h r.1 (lt_add_one _)
  let u₀ : ℕ→ℕ→Bool := fun _ _=>false
  let H (p : ℕ→ℕ→Bool) : PrefixClass E r.1.1 (Y u₀) :=
    ⟨Y p,hLow p u₀⟩
  have mH : Measurable H := mY.subtype_mk
  have W := readsClassVertex N.L ha E (Y u₀) r.1 le_rfl
  rw [Ordinal.sub_self,fs_zero] at W
  obtain ⟨w,mw,hw⟩ := W
  let vals (p : ℕ→ℕ→Bool) (i : ℕ) := w (H p,i)
  have mVals (i : ℕ) : Measurable (fun p=>vals p i) :=
    mw.comp (mH.prodMk measurable_const)
  have vw (p q : ℕ→ℕ→Bool) (i j : ℕ) :
      vertexEq E (Y p) (Y q) r.1 i j ↔ vals p i=vals q j := hw (H p,i) (H q,j)
  have vInc (p q : ℕ→ℕ→Bool) :
      (∀ i,∃ j,vertexEq E (Y p) (Y q) r.1 i j)↔range (vals p)⊆range (vals q) := by
    constructor
    · intro hh
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hh i
      exact ⟨j,((vw p q i j).mp hj).symm⟩
    · intro hh i
      obtain ⟨j,hj⟩ := hh (mem_range_self i)
      exact ⟨j,(vw p q i j).mpr hj.symm⟩
  have vEq (p q : ℕ→ℕ→Bool) : range (vals p)=range (vals q)↔rosterEq E (Y p) (Y q) r.1 := by
    rw [printedRange_eq_iff]
    exact and_congr (forall_congr' fun i=>exists_congr fun j=>(vw p q i j).symm)
      (forall_congr' fun j=>exists_congr fun i=>(vw p q i j).symm)
  have hMB : MeasurableSet {p : (ℕ→ℕ→Bool)×(ℕ→ℕ→Bool) | range (vals p.1)⊆range (vals p.2)} := by
    have Hset : {p : (ℕ→ℕ→Bool)×(ℕ→ℕ→Bool) | range (vals p.1)⊆range (vals p.2)} =
      ⋂ i : ℕ,⋃ j : ℕ,{p | vals p.1 i=vals p.2 j} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
      constructor
      · intro h i
        obtain ⟨j,hj⟩ := h (mem_range_self i)
        exact ⟨j,hj.symm⟩
      · intro h t
        rintro ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := h i
        exact ⟨j,hj.symm⟩
    rw [Hset]
    exact MeasurableSet.iInter (fun i=>MeasurableSet.iUnion (fun j=>
       measurableSet_eq_fun ((mVals i).comp measurable_fst) ((mVals j).comp measurable_snd)))
  let _ : PerfectSpace (ℕ→Bool) := printedCantor_perfect
  obtain ⟨x,y,hx,hy⟩ := TapeIncomparability.tapePair_comparison_incomparable vals
    hMB.baireMeasurableSet (fun p q => (vEq p q).trans ((hR p q).trans (hUp p q)))
  refine ⟨(G x).1,(G y).1,hLow x y,fun e=>hx ((vInc x y).mp e.1),?_⟩
  change printedPairOriginalType E r.1 (Y x) (Y y)=_
  exact ite_eq_left ⟨(vInc x y).not.mpr hx,(vInc y x).not.mpr hy⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedForcedTypes_incomparable_at_active
