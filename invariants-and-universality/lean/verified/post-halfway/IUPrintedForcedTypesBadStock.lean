import IUPrintedForcedTypesGoodStock
import IUPrintedTraceCountableBankStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open Chapter4.FiberTests VirtualBaire
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

private theorem printedBad_sourceRange_iff (x y : TraceTape) :
    (Jump Cantor).rel x y ↔ range x=range y := by
  change ((∀ i,∃ j,x i=y j) ∧ (∀ j,∃ i,x i=y j)) ↔ _
  constructor
  · rintro ⟨h,h'⟩
    exact Subset.antisymm (by rintro _ ⟨i,rfl⟩; obtain ⟨j,hj⟩:=h i; exact ⟨j,hj.symm⟩)
      (by rintro _ ⟨j,rfl⟩; exact h' j)
  · intro h
    exact ⟨fun i=>by
      obtain ⟨j,e⟩ : x i∈range y := h ▸ mem_range_self i
      exact ⟨j,e.symm⟩,fun j=>(show y j∈range x from h.symm ▸ mem_range_self j)⟩

/-- Two consecutive active output ranks force an actual B_k. Keep the
larger diagram of the G_k pair and the smaller source's anchored prefix;
the fixed countable trace bank cannot classify the free next FS jump. -/
theorem printedForcedTypes_bad_at_consecutive_active {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (_hc : Countable (Rank b)) (ha : Countable (Rank a))
    (F : ActualDiagram M→ActualDiagram N) (mF : Measurable F)
    (J : PrintedUnitCutChain a b)
    (read : ∀ r x y,ActualPrefix N r.1 (F x) (F y) ↔ ActualPrefix M (J.cut r) x y)
    (r t : J.Active) (hStep : r.1.1+1=t.1.1)
    (x y : ActualDiagram M) (Hgood : PrintedGoodActivePair M N F (J.cut (printedBeforeLevel r.1)) r.1 x y) :
    ∃ z : ActualDiagram M,ActualPrefix N r.1.1 (F z) (F y) ∧
      ¬rosterEq (printedDiagramSpec N.schedule) (F z) (F y) r.1 ∧
      printedPairOriginalType (printedDiagramSpec N.schedule) r.1 (F z) (F y)=.bad := by
  let k := r.1
  let l := t.1
  let D := printedDiagramSpec N.schedule
  let s := J.cut (printedBeforeLevel k)
  obtain ⟨anch,hPre,hInc0,hRev0,_⟩ := Hgood
  have e₀ : J.cut (printedAfterLevel k)=s+1 := (J.unitStep k).antisymm (by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt r.2)
  have eqK : printedBeforeLevel l=printedAfterLevel k := Subtype.ext hStep.symm
  have eqT : J.cut (printedAfterLevel l)=(s+1)+1 := by
    have ee : J.cut (printedAfterLevel l)=J.cut (printedBeforeLevel l)+1 :=
      (J.unitStep l).antisymm (by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt t.2)
    rw [ee,eqK,e₀]
  have hb : (s+1)+1≤b := eqT ▸ (J.monotone (show printedAfterLevel l≤printedLastLevel a
    from (printedAfterLevel l).2)).trans_eq J.atTop
  have Z := (M.interval (s+1) ((s+1)+1) x anch (lt_add_one _) hb).1
  have e : FS M.L (s+1+1-(s+1))=Jump Cantor := by
    rw [Ordinal.add_sub_cancel,←zero_add (1 : Ordinal.{u}),fs_add_one,fs_zero]
  rw [e] at Z
  obtain ⟨z,mz,eqZ,_⟩ := Z
  let X (v : TraceTape) : ActualDiagram N := F (z v).1
  have fix (v : TraceTape) : ActualPrefix N l.1 (X v) (F x) := by
    have h := read (printedBeforeLevel l) (z v).1 x
    have je : J.cut (printedBeforeLevel l)=s+1 := (congrArg J.cut eqK).trans e₀
    rw [je] at h
    exact h.mpr (z v).2
  have low (v : TraceTape) : ActualPrefix N k.1 (X v) (F y) :=
    (prefixEquivalence N.L ha D k.1).trans (fun j h=>fix v j (h.trans (hStep ▸ lt_add_one k.1))) hPre
  have hR0 (v : TraceTape) : rosterEq D (X v) (F x) k := fix v k (hStep ▸ lt_add_one k.1)
  let C := PrefixClass D k.1 (F y)
  let E (v : TraceTape) : C := ⟨X v,low v⟩
  let xC : C := ⟨F x,hPre⟩
  let yC : C := ⟨F y,(prefixEquivalence N.L ha D k.1).refl _⟩
  have mE : Measurable E := (mF.comp mz.subtype_coe).subtype_mk
  obtain ⟨pa,hlt,he⟩ := shape_at_successor hStep (D.shape l)
  have hEarly (q : ParentSpec l) (hq : pa=some q) : q.rank.1.1<k.1 := by
    have hp : parentSpec (D.shape l)=some q := by rw [he,hq]; rfl
    rw [(printedDiagramAddressData N.schedule).nodeParent l] at hp
    exact printedParent_below_window N.schedule (printedWidthTwo_of_ladder_spacing N.spacing)
      k l (windowFirst_le_second k l hStep.symm) q hp
  obtain ⟨f,g,_,mg,I,W,_,T⟩ := printedTraceClass_readout N ha k l hStep hlt pa he hEarly (F y)
  have eqFirst (v : TraceTape) : range (f (E v))=range (f xC) := by
    refine Subset.antisymm ((I (E v) xC).mpr (hR0 v).1) ((I xC (E v)).mpr ?_)
    intro j
    obtain ⟨i,hi⟩ := (hR0 v).2 j
    exact ⟨i,printedPairVertex_symm N.schedule ha k hi⟩
  have inc (v : TraceTape) : ∀ i,∃ j,vertexEq D (X v) (F y) k i j :=
    (I (E v) yC).mp (by rw [eqFirst]; exact (I xC yC).mpr hInc0)
  have rev (v : TraceTape) : ¬∀ j,∃ i,vertexEq D (F y) (X v) k j i := by
    intro H
    apply hRev0
    apply (I yC xC).mp
    rw [←eqFirst v]
    exact (I yC (E v)).mpr H
  have notAll : ¬∀ v,PrintedPairOriginalNextCovers D k (X v) (F y) := by
    intro all
    let Q (j : ℕ) := range (g yC j) ∩ range (f xC)
    have cQ (j : ℕ) : (Q j).Countable := (countable_range _).mono inter_subset_left
    let G := g ∘ E
    have hCover (v : TraceTape) (i : ℕ) : ∃ j,range (G v i)=Q j := by
      obtain ⟨j,hj⟩ := all v l hStep hlt pa he i
      refine ⟨j,?_⟩
      have hTr := (T (E v) yC i j (inc v)).mpr hj
      rw [eqFirst v] at hTr
      exact hTr
    obtain ⟨map,mmap,cmp⟩ := printedTrace_rows_countable_bank_smooth G (mg.comp mE) Q cQ hCover
    have high (v w : TraceTape) : rosterEq D (X v) (X w) l ↔ range v=range w := by
      have proper (v w : TraceTape) : ActualPrefix N l.1 (X v) (X w) :=
        (prefixEquivalence N.L ha D l.1).trans (fix v) ((prefixEquivalence N.L ha D l.1).symm (fix w))
      have here (v w : TraceTape) : rosterEq D (X v) (X w) l ↔ ActualPrefix N (l.1+1) (X v) (X w) := by
        refine ⟨?_,fun h=>h l (lt_add_one _)⟩
        intro h q hq
        by_cases ee : q=l
        · exact ee.symm ▸ h
        · exact proper v w q (lt_of_le_of_ne (lt_add_one_iff.mp hq) (fun k=>ee (Subtype.ext k)))
      have h := read (printedAfterLevel l) (z v).1 (z w).1
      rw [eqT] at h
      exact (here v w).trans (h.trans ((eqZ v w).symm.trans (printedBad_sourceRange_iff _ _)))
    have codeMatch (v w : TraceTape) : PrintedTraceRowMatch (G v) (G w)↔rosterEq D (X v) (X w) l := by
      exact and_congr
        (forall_congr' fun i=>exists_congr fun j=>W (E v) (E w) i j)
        (forall_congr' fun j=>exists_congr fun i=>W (E v) (E w) i j)
    have hBad : Reduces (Jump Cantor) Cantor :=
      ⟨map,mmap,fun v w=>(printedBad_sourceRange_iff _ _).trans
        ((high v w).symm.trans ((codeMatch v w).symm.trans (cmp v w)))⟩
    have no := fs_successor_not_reduces M.L 0
    rw [fs_add_one,fs_zero] at no
    exact no hBad
  push Not at notAll
  obtain ⟨v,fail⟩ := notAll
  refine ⟨(z v).1,low v,fun h=>rev v (fun j=>by
    obtain ⟨i,hi⟩ := h.2 j
    exact ⟨i,printedPairVertex_symm N.schedule ha k hi⟩),?_⟩
  change printedPairOriginalType D k (X v) (F y)=_
  unfold printedPairOriginalType
  rw [ite_eq_right (fun h=>h.1 (inc v))]
  exact ite_eq_right (fun h=>fail (h.1 (inc v)))

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedForcedTypes_bad_at_consecutive_active
