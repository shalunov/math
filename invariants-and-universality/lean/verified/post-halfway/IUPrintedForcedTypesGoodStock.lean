import IUPrintedTraceClassReadoutStock
import IUPrintedTwoLayerVirtualTraceStock
import IUPrintedActiveFullSourceSliceStock
import IUPrintedForcedTypesCutVectorStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open Chapter4.FiberTests VirtualBaire
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

private theorem traceTape_range_iff (x y : TraceTape) :
    range x=range y ↔ (∀ i,∃ j,x i=y j) ∧ (∀ j,∃ i,x i=y j) := by
  constructor
  · intro h
    exact ⟨fun i=>by
      obtain ⟨j,hj⟩ : x i∈range y := h ▸ mem_range_self i
      exact ⟨j,hj.symm⟩,fun j=>(show y j∈range x from h.symm ▸ mem_range_self j)⟩
  · rintro ⟨h,h'⟩
    exact Subset.antisymm (by rintro _ ⟨i,rfl⟩; obtain ⟨j,hj⟩:=h i; exact ⟨j,hj.symm⟩)
      (by rintro _ ⟨j,rfl⟩; exact h' j)

def PrintedGoodActivePair {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (F : ActualDiagram M→ActualDiagram N) (s : Ordinal.{u}) (k : Rank a)
    (x y : ActualDiagram M) : Prop :=
  goodAnchoring (printedDiagramSpec M.schedule) (s+1) x ∧
  ActualPrefix N k.1 (F x) (F y) ∧
  (∀ i,∃ j,vertexEq (printedDiagramSpec N.schedule) (F x) (F y) k i j) ∧
  (¬∀ j,∃ i,vertexEq (printedDiagramSpec N.schedule) (F y) (F x) k j i) ∧
  PrintedPairOriginalNextCovers (printedDiagramSpec N.schedule) k (F x) (F y)

theorem PrintedGoodActivePair.firstDifference {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank a)) (F : ActualDiagram M→ActualDiagram N)
    {s : Ordinal.{u}} {k : Rank a} {x y : ActualDiagram M}
    (h : PrintedGoodActivePair M N F s k x y) :
    ActualPrefix N k.1 (F x) (F y) ∧
    ¬rosterEq (printedDiagramSpec N.schedule) (F x) (F y) k ∧
    printedPairOriginalType (printedDiagramSpec N.schedule) k (F x) (F y)=.good := by
  obtain ⟨_,hp,hl,hr,hn⟩ := h
  refine ⟨hp,fun e=>hr (fun j=>by
    obtain ⟨i,hi⟩ := e.2 j
    exact ⟨i,printedPairVertex_symm N.schedule hc k hi⟩),?_⟩
  unfold printedPairOriginalType
  rw [ite_eq_right (fun h=>h.1 hl)]
  exact ite_eq_left ⟨fun _=>hn,fun h=>False.elim (hr h)⟩

/-- Actual G_k witnesses at every active rank. The nonterminal proof reads
the literal parent and shared-neighbor trace of actual output rows. The
smaller witness also has good anchoring at the next input rank. -/
theorem printedForcedTypes_good_at_active {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a))
    (F : ActualDiagram M→ActualDiagram N) (mF : Measurable F)
    (red : ∀ x y,ActualPrefix M b x y ↔ ActualPrefix N a (F x) (F y))
    (J : PrintedUnitCutChain a b)
    (read : ∀ r x y,ActualPrefix N r.1 (F x) (F y) ↔ ActualPrefix M (J.cut r) x y)
    (r : J.Active) :
    ∃ x y,PrintedGoodActivePair M N F (J.cut (printedBeforeLevel r.1)) r.1 x y := by
  let k := r.1
  let D := printedDiagramSpec N.schedule
  let s := J.cut (printedBeforeLevel k)
  have eSuc : J.cut (printedAfterLevel k)=s+1 := (J.unitStep k).antisymm (by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt r.2)
  have hb : s+1≤b := eSuc ▸ (J.monotone (show printedAfterLevel k≤printedLastLevel a
    from (printedAfterLevel k).2)).trans_eq J.atTop
  have hs : s<b := (lt_add_one s).trans_le hb
  obtain ⟨source,ms,lo,step,full,good⟩ := printedActiveLiteralFullSourceSlice M hc s hs
  let X (x : TraceTape) := F (source x)
  have mx : Measurable X := mF.comp ms
  have low (x y : TraceTape) : ActualPrefix N k.1 (X x) (X y) :=
    (read (printedBeforeLevel k) (source x) (source y)).mpr (lo x y)
  have upper (x y : TraceTape) : ActualPrefix N (k.1+1) (X x) (X y) ↔ range x=range y := by
    have h := read (printedAfterLevel k) (source x) (source y)
    rw [eSuc] at h
    exact h.trans (step x y).symm
  have baseRoster (x y : TraceTape) : rosterEq D (X x) (X y) k ↔ range x=range y := by
    refine Iff.trans ⟨?_,fun h=>h k (lt_add_one _)⟩ (upper x y)
    intro eq u hu
    by_cases e : u=k
    · exact e.symm ▸ eq
    · exact low x y u (lt_of_le_of_ne (lt_add_one_iff.mp hu) (fun h=>e (Subtype.ext h)))
  let u₀ : TraceTape := fun _ _=>false
  let C := PrefixClass D k.1 (X u₀)
  let H (x : TraceTape) : C := ⟨X x,low x u₀⟩
  have mH : Measurable H := mx.subtype_mk
  have eqOfInc (x y : TraceTape) :
      ((∀ i,∃ j,vertexEq D (X x) (X y) k i j) ∧ (∀ j,∃ i,vertexEq D (X y) (X x) k j i))
      ↔ range x=range y := by
    apply Iff.trans ?_ (baseRoster x y)
    exact and_congr Iff.rfl (forall_congr' fun j=>exists_congr fun i=>
      ⟨printedPairVertex_symm N.schedule ha k,printedPairVertex_symm N.schedule ha k⟩)
  by_cases ht : k.1+1<a
  · let t : Rank a := ⟨k.1+1,ht⟩
    obtain ⟨p,hlt,e⟩ := shape_at_successor (show k.1+1=t.1 from rfl) (D.shape t)
    have pEarly (q : ParentSpec t) (hq : p=some q) : q.rank.1.1<k.1 := by
      have hp : parentSpec (D.shape t)=some q := by rw [e,hq]; rfl
      rw [(printedDiagramAddressData N.schedule).nodeParent t] at hp
      exact printedParent_below_window N.schedule (printedWidthTwo_of_ladder_spacing N.spacing) k t
        (windowFirst_le_second k t rfl) q hp
    obtain ⟨f,g,mf,mg,hInc,hVertex,hSubset,tr⟩ := printedTraceClass_readout N ha k t rfl hlt p e pEarly (X u₀)
    let f₀ := f ∘ H
    let g₀ := g ∘ H
    have eF (x y : TraceTape) : range (f₀ x)=range (f₀ y)↔range x=range y := by
      rw [←eqOfInc x y,Set.Subset.antisymm_iff]
      exact and_congr (hInc (H x) (H y)) (hInc (H y) (H x))
    have eG (x y : TraceTape) (h : range x=range y) :
        (JumpTree.step (JumpTree.step .real)).small.rel (g₀ x) (g₀ y) := by
      have v := (red _ _).mp ((full x y).mp h) t t.2
      change (∀ i,∃ j,(JumpTree.step .real).small.rel (g₀ x i) (g₀ y j)) ∧
        (∀ j,∃ i,(JumpTree.step .real).small.rel (g₀ x i) (g₀ y j))
      exact ⟨fun i=>by
        obtain ⟨j,hj⟩ := v.1 i
        exact ⟨j,(traceTape_range_iff _ _).mp ((hVertex (H x) (H y) i j).mpr hj)⟩,
        fun j=>by
        obtain ⟨i,hi⟩ := v.2 j
        exact ⟨i,(traceTape_range_iff _ _).mp ((hVertex (H x) (H y) i j).mpr hi)⟩⟩
    obtain ⟨x,y,xy,hTr⟩ := printed_firstName_actual_comparable_with_traces f₀ (mf.comp mH) g₀
      (mg.comp mH) eF eG (fun x i=>hSubset (H x) i)
    have inc := (hInc (H x) (H y)).mp xy.le
    have rev : ¬∀ i,∃ j,vertexEq D (X y) (X x) k i j := fun h=>
      xy.ne (Subset.antisymm xy.le ((hInc (H y) (H x)).mpr h))
    refine ⟨source x,source y,good x,low x y,inc,rev,?_⟩
    apply (printedPairOriginalNextCovers_iff_actual D k t rfl hlt p e (X x) (X y)).mpr
    intro i
    obtain ⟨j,hj⟩ := hTr i
    exact ⟨j,(tr (H x) (H y) i j inc).mp hj⟩
  · have R := readsClassVertex N.L ha D (X u₀) k le_rfl
    rw [Ordinal.sub_self,fs_zero] at R
    obtain ⟨w,mw,hw⟩ := R
    let f₀ (x : TraceTape) (i : ℕ) := w (H x,i)
    have mf₀ : Measurable f₀ := measurable_pi_iff.mpr (fun i=>mw.comp (mH.prodMk measurable_const))
    have labels (x y : TraceTape) (i j : ℕ) :
        vertexEq D (X x) (X y) k i j ↔ f₀ x i=f₀ y j := hw (H x,i) (H y,j)
    have exactF (x y : TraceTape) : range (f₀ x)=range (f₀ y)↔range x=range y :=
      ((traceTape_range_iff _ _).trans (and_congr
        (forall_congr' fun i=>exists_congr fun j=>(labels x y i j).symm)
        (forall_congr' fun j=>exists_congr fun i=>(labels x y i j).symm))).trans (baseRoster x y)
    obtain ⟨x,y,xy⟩ := printed_firstName_actual_strictly_comparable f₀ mf₀ exactF
    have inc (x y : TraceTape) : range (f₀ x)⊆range (f₀ y) ↔ ∀ i,∃ j,vertexEq D (X x) (X y) k i j := by
      constructor
      · intro h i
        obtain ⟨j,hj⟩ := h (mem_range_self i)
        exact ⟨j,(labels x y i j).mpr hj.symm⟩
      · intro h
        rintro _ ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := h i
        exact ⟨j,((labels x y i j).mp hj).symm⟩
    refine ⟨source x,source y,good x,low x y,(inc x y).mp xy.le,
      fun h=>xy.ne (Subset.antisymm xy.le ((inc y x).mpr h)),?_⟩
    intro t he
    exact False.elim (ht (he ▸ t.2))

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedForcedTypes_good_at_active
