import IUPrintedConcreteFirstKindTransportStock
import IUPrintedCorpusTerminalNewClassDonorsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {k : Rank a} {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem terminal_newFirstClass
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::l) u)≠A (printedLookupKey tag r (n::l) v))
    (R : PrintedConcretePairReadback S hc tag E Q
      (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (i₀ : ℕ) (hp₀ : (actualPairRankPosition S P k r b i₀).1=w)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hCommon : ∀ q∈lower,P.splitCommonRaw S k b q.1)
    (Used : Finset ℕ) (part : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    ∃ i, (actualPairRankPosition S P k r b i).1=w ∧
      (P.classDigitRaw S k r hr b i).1.1=(P.classDigitRaw S k r hr b i₀).1.1 ∧
      (∀ j∈Used,P.firstClassKey S k r hr b i≠P.firstClassKey S k r hr b j) ∧
      ∀ z₀∈lower, occurrenceReadRaw P S k z (.bit b k r hr.symm i z₀.1)=z₀.2 := by
  let D := printedDiagramSpec S
  let T := fun r l B=>A (printedLookupKey tag r l B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let old := fun b : Bool=>if b then C y else C x
  obtain ⟨p,hlt,h,hOwners⟩ := R.firstOwner r hr
  let parent := printedMotionParent (F b).inverse p ((scheduleNode S r).physicalParentCode w)
  let other := printedMotionParent (F (!b)).inverse p ((scheduleNode S r).physicalParentCode w)
  let low := lower.map (fun u=>(((F b).perm k).symm u.1,u.2))
  let V := Used.image (fun i=>((F b).perm r).symm i)
  let u₀ := ((F b).perm r).symm i₀
  let kind := (P.classDigitRaw S k r hr b i₀).1.1
  have hLow : (low.map Prod.fst).Nodup := by
    simpa only [low,List.map_map,Function.comp_def] using hLo.map ((F b).perm k).symm.injective
  have hShared (q : ℕ×Bool) (hq : q∈low) (e : PrintedAlphabetName D k)
      (he : e∈(renderedPrintedOutput S hc E (if b then y else x) k q.1).word) :
      e∈PrintedSharedNamesLeft D (if b then y else x) (if b then x else y) k := by
    obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hq
    exact R.splitCommon_sharedWord hT hP b q'.1 (hCommon _ hq') e he
  have hp : parentSpec (D.shape r)=p := by rw [h]; rfl
  have hpU : printedHasParent (D:=D) p parent u₀ :=
    (printedNormalize_Parent_iff S P k r (F b) b p hp w u₀).mp (by simpa only [u₀,Equiv.apply_symm_apply] using hp₀)
  let X := printedSharedClassKeyLeft S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y)
  let Y := printedSharedClassKeyRight S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y)
  have hKind : (∃ j, printedHasParent (D:=D) p other j ∧ X u₀=Y j) ↔ decide (kind=.twoSided)=true :=
    (R.firstClass_twoSided_iff_original_keys r hr hlt p h w b i₀ hp₀).symm.trans (Iff.of_eq decide_eq_true_eq).symm
  obtain ⟨i,hi,hFresh,hNew,hRead⟩ := printedActualCorpus_terminal_new_first_class_donor
    S hc tag E Q parts A hA r k hr.symm hlt p h (if b then y else x) (if b then x else y)
    parent other u₀ part hpU (R.pairedCatalogueParent_of_normalized hT gap hP r hr hlt p h w b)
    (decide (kind=.twoSided)) hKind low V hLow hShared
  let i' := (F b).perm r i
  have eI : ((F b).perm r).symm i'=i := Equiv.symm_apply_apply _ _
  have hI : (actualPairRankPosition S P k r b i').1=w :=
    (printedNormalize_Parent_iff S P k r (F b) b p hp w i).mpr hi
  have hKind' := R.firstClass_twoSided_iff_original_keys r hr hlt p h w b i' hI
  rw [eI] at hKind'
  have hNewKind : (P.classDigitRaw S k r hr b i').1.1=.twoSided ↔ kind=.twoSided :=
    hKind'.trans (hNew.trans (Iff.of_eq decide_eq_true_eq))
  have hKindEqual : (P.classDigitRaw S k r hr b i').1.1=kind := by
    have H₁ := (P.classDigitRaw S k r hr b i').1.2.2
    have H₂ : kind.incident b=true := (P.classDigitRaw S k r hr b i₀).1.2.2
    generalize (P.classDigitRaw S k r hr b i').1.1=c at H₁ hNewKind ⊢
    generalize kind=d at H₂ hNewKind ⊢
    cases b <;> cases c <;> cases d <;> simp_all [SplitClassKind.incident]
  refine ⟨i',hI,hKindEqual,?_,?_⟩
  · intro j hj he
    have hPar := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst he)
    have H := (hOwners b b i' j hPar).mp he
    rw [eI] at H
    have EqKey := (printedOriginalFirstKey_orient_iff S hc E r k hr.symm hlt p h x y b b b _ _).mp H
    have E' : X i = X ((F b).perm r |>.symm j) := by
      simpa [printedOrientedFirstKey,X] using EqKey
    exact hFresh _ (Finset.mem_image_of_mem _ hj) E'
  · intro z₀ hz
    have EqBit := hRead (((F b).perm k).symm z₀.1,z₀.2) (List.mem_map_of_mem hz)
    have HB := printedNormalize_bit_at_image S P k F old b k r hr.symm i (((F b).perm k).symm z₀.1)
    rw [Equiv.apply_symm_apply] at HB
    apply HB.trans
    rw [occurrenceReadRaw_bit P S k old b r ⟨k,hlt⟩ hr.symm _ _ p h]
    cases b <;> exact EqBit

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.terminal_newFirstClass
