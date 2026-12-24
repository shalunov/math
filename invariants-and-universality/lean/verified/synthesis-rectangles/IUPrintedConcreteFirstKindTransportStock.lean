import IUPrintedConcretePairPortTransportStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem PairWindowSpec.firstClass_twoSided_of_otherSide {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1)
    (b : Bool) (i j : ℕ) (he : P.firstClassKey S k r hr b i=P.firstClassKey S k r hr (!b) j) :
    (P.classDigitRaw S k r hr b i).1.1=.twoSided := by
  have hi := (P.classDigitRaw S k r hr b i).1.2.2
  have hj := (P.classDigitRaw S k r hr (!b) j).1.2.2
  have e : (P.classDigitRaw S k r hr b i).1.1=(P.classDigitRaw S k r hr (!b) j).1.1 :=
    congrArg (fun q : PrintedFirstClassKey=>q.2.1) he
  rw [←e] at hj
  generalize hp : (P.classDigitRaw S k r hr b i).1.1=c at hi hj ⊢
  cases b <;> cases c <;> simp_all [SplitClassKind.incident]

def printedOrientedFirstKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (b c : Bool) (i : ℕ) :
    PrintedPairedFiniteWord (printedDiagramSpec S) (if b then y else x) (if b then x else y) s→
      PrintedRestrictionCode :=
  if c=b then printedSharedClassKeyLeft S hc E r s hs hlt p h (if b then y else x) (if b then x else y) i
  else printedSharedClassKeyRight S hc E r s hs hlt p h (if b then y else x) (if b then x else y) i

theorem printedOriginalFirstKey_orient_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (b c d : Bool) (i j : ℕ) :
    printedOriginalFirstKey S hc E r s hs hlt p h x y c i=
      printedOriginalFirstKey S hc E r s hs hlt p h x y d j ↔
    printedOrientedFirstKey S hc E r s hs hlt p h x y b c i=
      printedOrientedFirstKey S hc E r s hs hlt p h x y b d j := by
  cases b
  · cases c <;> cases d <;> exact Iff.rfl
  · let D := printedDiagramSpec S
    let W := printedPairedFiniteWord_swap D L hc x y s
    have H (c : Bool) (i : ℕ) :
        printedOrientedFirstKey S hc E r s hs hlt p h x y true c i ∘ W=
          printedOriginalFirstKey S hc E r s hs hlt p h x y c i := by
      cases c
      · exact printedSharedClassKey_swap_right S hc E r s hs hlt p h x y i
      · exact printedSharedClassKey_swap_left S hc E r s hs hlt p h x y i
    rw [←H c i,←H d j]
    exact W.surjective.injective_comp_right.eq_iff

namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a→List ℕ→PrintedRestrictionCode→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem pairedCatalogueParent_of_normalized
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (w : (scheduleNode S r).physicalParent) (b : Bool) :
    let w₀ := (scheduleNode S r).physicalParentCode w
    PrintedPairedCatalogueParent S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y)
      (printedMotionParent (F b).inverse p w₀) (printedMotionParent (F (!b)).inverse p w₀) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let w₀ := (scheduleNode S r).physicalParentCode w
  have hPaired : PrintedPairedCatalogueParent S hc E r k hr.symm hlt p h x y
      (printedMotionParent (F false).inverse p w₀) (printedMotionParent (F true).inverse p w₀) := by
    apply printedPairedCatalogueParent_of_common_records
    intro q hq
    have hA : parentSpec (D.shape r)=some q := by rw [h,hq]; rfl
    rw [(printedDiagramAddressData S).nodeParent] at hA
    have hp := printedParent_below_window S gap k r (windowFirst_le_second k r hr) q hA
    have H := R.original_prior_at_same_position q.rank.1 hp w₀
    have H' := (printedCorpusRankInterface_of_trials S hc tag E Q T hT q.rank.1 x y
      (fun t ht=>hP t (ht.trans hp))).readback _ _ H
    exact ⟨hp.le,by simpa only [hq,printedMotionParent,RawReindexing.inverse] using H'⟩
  cases b
  · exact hPaired
  · exact printedPairedCatalogueParent_symm S hc E r k hr.symm hlt p h x y _ _ hPaired

theorem firstClass_twoSided_iff_original_keys
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (w : (scheduleNode S r).physicalParent) (b : Bool) (i : ℕ)
    (hp₀ : (actualPairRankPosition S P k r b i).1=w) :
    let D := printedDiagramSpec S
    let w' := (scheduleNode S r).physicalParentCode w
    (P.classDigitRaw S k r hr b i).1.1=.twoSided ↔
      ∃ j, printedHasParent (D:=D) p (printedMotionParent (F (!b)).inverse p w') j ∧
        printedSharedClassKeyLeft S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y)
          ((F b).perm r |>.symm i)=
        printedSharedClassKeyRight S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y) j := by
  obtain ⟨p',hlt',h',hRead⟩ := R.firstOwner r hr
  have E : p'=p := by
    have e := congrArg parentSpec (h'.symm.trans h)
    exact e
  subst p'
  have HP : parentSpec ((printedDiagramSpec S).shape r)=p := by rw [h]; rfl
  let w' := (scheduleNode S r).physicalParentCode w
  have H (j : ℕ) (hPar : (actualPairRankPosition S P k r (!b) j).1=w) :
      P.firstClassKey S k r hr b i=P.firstClassKey S k r hr (!b) j ↔
        printedSharedClassKeyLeft S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y)
          ((F b).perm r |>.symm i)=
        printedSharedClassKeyRight S hc E r k hr.symm hlt p h (if b then y else x) (if b then x else y)
          ((F (!b)).perm r |>.symm j) :=
    (hRead b (!b) i j (hp₀.trans hPar.symm)).trans
      (by cases b <;> exact printedOriginalFirstKey_orient_iff S hc E r k hr.symm hlt p h x y _ _ _ _ _)
  constructor
  · intro h
    obtain ⟨j,hj⟩ := P.twoSidedClass_has_other_slot S k r hr b i h
    have hPar : (actualPairRankPosition S P k r (!b) j).1=w :=
      ((scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst hj)).symm.trans hp₀
    let j' := ((F (!b)).perm r).symm j
    have ej : (F (!b)).perm r j'=j := Equiv.apply_symm_apply _ _
    refine ⟨j',(printedNormalize_Parent_iff S P k r (F (!b)) (!b) p HP w j').mp (ej.symm ▸ hPar),
      (H j hPar).mp hj⟩
  · rintro ⟨j,hPar,hj⟩
    have HJ := (printedNormalize_Parent_iff S P k r (F (!b)) (!b) p HP w j).mpr hPar
    have HR := H ((F (!b)).perm r j) HJ
    rw [Equiv.symm_apply_apply] at HR
    exact P.firstClass_twoSided_of_otherSide S k r hr b i _ (HR.mpr hj)

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.firstClass_twoSided_iff_original_keys
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.pairedCatalogueParent_of_normalized
