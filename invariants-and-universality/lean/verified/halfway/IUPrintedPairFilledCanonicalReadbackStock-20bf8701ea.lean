import IUPrintedPairFilledFirstClassFlagsStock
import IUPrintedPairTerminalAugmentationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- This quantifies the actual immediate rank and its actual shape.
At a terminal split the predicate is vacuous. -/
def PrintedPairOriginalNextCovers {a : Ordinal.{u}} (D : DiagramSpec a) (s : Rank a)
    (x y : Diagram D) : Prop :=
  ∀ (r : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (p : Option (ParentSpec r))
    (e : D.shape r=.successor ⟨s,hLt⟩ hs p),
    ∀ i,∃ j,PrintedRawSuccessorTrace D r s hs hLt p e x y i j

theorem printedPairOriginalNextCovers_iff_actual {a : Ordinal.{u}} (D : DiagramSpec a)
    (s r : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (p : Option (ParentSpec r))
    (e : D.shape r=.successor ⟨s,hLt⟩ hs p) (x y : Diagram D) :
    PrintedPairOriginalNextCovers D s x y ↔
    ∀ i,∃ j,PrintedRawSuccessorTrace D r s hs hLt p e x y i j := by
  constructor
  · exact fun h=>h r hs hLt p e
  · intro H r' hs' hLt' p' e'
    have hr : r'=r := Subtype.ext (hs'.symm.trans hs)
    subst r'
    have hp : p'=p := by
      have h := congrArg parentSpec (e'.symm.trans e)
      exact h
    subst p'
    exact H

/-- The literal symmetric I/G/B kind at the first unequal roster;
successor trace is tested only on the included side. -/
def printedPairOriginalType {a : Ordinal.{u}} (D : DiagramSpec a) (s : Rank a)
    (x y : Diagram D) : PrintedPairColorType :=
  let L := ∀ i,∃ j,vertexEq D x y s i j
  let R := ∀ i,∃ j,vertexEq D y x s i j
  if ¬L ∧ ¬R then .incomparable
  else if (L→PrintedPairOriginalNextCovers D s x y) ∧
      (R→PrintedPairOriginalNextCovers D s y x) then .good else .bad

private theorem pairType_terminal_iff {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (s : Rank a) (hTop : ¬s.1+1<a)
    (x y : Diagram (printedDiagramSpec S)) :
    printedPairOriginalType (printedDiagramSpec S) s x y=printedTerminalPairType (printedDiagramSpec S) s x y := by
  let D := printedDiagramSpec S
  have hL (x y : Diagram D) : PrintedPairOriginalNextCovers D s x y :=
    fun r hs=>False.elim (hTop (hs ▸ r.2))
  have hR : (∀ i,∃ j,vertexEq D y x s i j) ↔ (∀ j,∃ i,vertexEq D x y s i j) :=
    ⟨fun h i=>by obtain ⟨j,hj⟩ := h i; exact ⟨j,printedPair_value_flip S hc y x s i j hj⟩,
      fun h j=>by obtain ⟨i,hi⟩ := h j; exact ⟨i,printedPair_value_flip S hc x y s i j hi⟩⟩
  unfold printedPairOriginalType printedTerminalPairType
  dsimp only
  rw [propext hR]
  have hh : ((∀ i,∃ j,vertexEq D x y s i j)→PrintedPairOriginalNextCovers D s x y) ∧
      ((∀ j,∃ i,vertexEq D x y s i j)→PrintedPairOriginalNextCovers D s y x) :=
    ⟨fun _=>hL x y,fun _=>hL y x⟩
  rw [ite_eq_left hh]

private theorem pairOriginal_flags_classify (P : PairWindowSpec) (L R S T : Prop)
    (hL : P.privatePart false=false↔L) (hR : P.privatePart true=false↔R)
    (lO : P.occurs .leftOnly↔¬S ∨ ¬L) (rO : P.occurs .rightOnly↔¬T ∨ ¬R) :
    let ty := if ¬L ∧ ¬R then PrintedPairColorType.incomparable
      else if (L→S) ∧ (R→T) then .good else .bad
    P=ty.canonicalWindow True ∨ P=(ty.canonicalWindow True).reverseSides := by
  dsimp only
  have trueOfNotFalse (b : Bool) (h : ¬ b=false) : b=true := by cases b <;> simp_all
  by_cases l : L
  · have lf := hL.mpr l
    have r : ¬R := fun rr=>by simpa [lf,hR.mpr rr] using P.distinct
    have rt := trueOfNotFalse _ (hR.not.mpr r)
    left
    by_cases s : S
    · have hO : P.occurs .rightOnly := rO.mpr (Or.inr r)
      have hN : ¬P.occurs .leftOnly := by simp [lO,l,s]
      simp only [l,r,s,not_true_eq_false,false_and,ite_false,false_implies,true_implies,and_self,ite_true]
      refine P.eq_of_flags (PrintedPairColorType.good.canonicalWindow True) ?_ ?_
      · funext b; cases b <;> simp [lf,rt,PrintedPairColorType.canonicalWindow]
      · funext K; apply propext; cases K <;> simp [P.twoSided,hO,hN,PrintedPairColorType.canonicalWindow]
    · have hO : P.occurs .rightOnly := rO.mpr (Or.inr r)
      have hN : P.occurs .leftOnly := lO.mpr (Or.inl s)
      simp only [l,not_true_eq_false,false_and,ite_false,true_implies,s,false_and]
      refine P.eq_of_flags (PrintedPairColorType.bad.canonicalWindow True) ?_ ?_
      · funext b; cases b <;> simp [lf,rt,PrintedPairColorType.canonicalWindow]
      · funext K; apply propext; cases K <;> simp [P.twoSided,hO,hN,PrintedPairColorType.canonicalWindow]
  · have lt := trueOfNotFalse _ (hL.not.mpr l)
    by_cases r : R
    · have rf := hR.mpr r
      right
      by_cases t : T
      · have hO : P.occurs .leftOnly := lO.mpr (Or.inr l)
        have hN : ¬P.occurs .rightOnly := by simp [rO,r,t]
        simp only [l,r,not_true_eq_false,and_false,ite_false,false_implies,true_implies,t,and_self,ite_true]
        refine P.eq_of_flags ((PrintedPairColorType.good.canonicalWindow True).reverseSides) ?_ ?_
        · funext b; cases b <;> simp [lt,rf,PrintedPairColorType.canonicalWindow,PairWindowSpec.reverseSides]
        · funext K; apply propext; cases K <;> simp [P.twoSided,hO,hN,PrintedPairColorType.canonicalWindow,PairWindowSpec.reverseSides,SplitClassKind.op]
      · have hO : P.occurs .leftOnly := lO.mpr (Or.inr l)
        have hN : P.occurs .rightOnly := rO.mpr (Or.inl t)
        simp only [l,r,not_true_eq_false,and_false,ite_false,false_implies,true_implies,t,and_false]
        refine P.eq_of_flags ((PrintedPairColorType.bad.canonicalWindow True).reverseSides) ?_ ?_
        · funext b; cases b <;> simp [lt,rf,PrintedPairColorType.canonicalWindow,PairWindowSpec.reverseSides]
        · funext K; apply propext; cases K <;> simp [P.twoSided,hO,hN,PrintedPairColorType.canonicalWindow,PairWindowSpec.reverseSides,SplitClassKind.op]
    · have rt := trueOfNotFalse _ (hR.not.mpr r)
      have hO : P.occurs .leftOnly := lO.mpr (Or.inr l)
      have hN : P.occurs .rightOnly := rO.mpr (Or.inr r)
      left
      simp only [l,r,not_false_eq_true,and_self,ite_true]
      refine P.eq_of_flags (PrintedPairColorType.incomparable.canonicalWindow True) ?_ ?_
      · funext b; cases b <;> simp [lt,rt,PrintedPairColorType.canonicalWindow]
      · funext K; apply propext; cases K <;> simp [P.twoSided,hO,hN,PrintedPairColorType.canonicalWindow]

/-- At every first difference the published chart normal form is the
canonical physical I/G/B window, or exactly its side reversal.
This statement does not use any genericity of the raw input or of
the preaugmentation. -/
theorem printedPairFilled_canonical_readback {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators (printedDiagramSpec M.schedule))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (B B' : PrintedRestrictionCode), B≠B'→∃ n,T r (n::l) B≠T r (n::l) B')
    (k : Rank a) (x y z w : ActualDiagram M) (hPre : ActualPrefix M k.1 x y)
    (hDiff : ¬rosterEq (printedDiagramSpec M.schedule) x y k) :
    let D := printedDiagramSpec M.schedule
    let ty := printedPairOriginalType D k x y
    ∃ (P : PairWindowSpec) (F : Bool→RawReindexing D),
      (P=ty.canonicalWindow (k.1+1<a) ∨ P=(ty.canonicalWindow (k.1+1<a)).reverseSides) ∧
      PrintedConcretePairReadback M.schedule hc tag E Q T k
        (printedPairFilled M.schedule x z) (printedPairFilled M.schedule y w) P F := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let gap := printedWidthTwo_of_ladder_spacing M.spacing
  have hp : Prefix D k.1 X Y := (printedPairFilled_prefix_iff S hc x y z w k.1).mpr hPre
  have sym (x y : Diagram D) (r : Rank a) :
      (∀ j,∃ i,vertexEq D x y r i j) ↔ ∀ j,∃ i,vertexEq D y x r j i :=
    ⟨fun h j=>by obtain ⟨i,hi⟩ := h j; exact ⟨i,printedPair_value_flip S hc x y r i j hi⟩,
      fun h j=>by obtain ⟨i,hi⟩ := h j; exact ⟨i,printedPair_value_flip S hc y x r j i hi⟩⟩
  have LL := printedPairFilled_roster_coverage S hc x y z w k hPre
  have RR := printedPairFilled_roster_coverage S hc y x w z k
    ((prefixEquivalence M.L hc D k.1).symm hPre)
  have hDX : ¬rosterEq D X Y k := by
    intro h
    exact hDiff ⟨LL.mp h.1,(sym x y k).mpr (RR.mp ((sym X Y k).mp h.2))⟩
  by_cases ht : k.1+1<a
  · let r : Rank a := ⟨k.1+1,ht⟩
    obtain ⟨P,F,⟨p,hlt,e,q,hPar,hOcc⟩,R⟩ :=
      printedConcreteCorpus_pair_readback_with_successor_exact_occurs S hc tag E Q T hT
        gap k r rfl X Y hp hDX
    have hL : P.privatePart false=false ↔ ∀ i,∃ j,vertexEq D x y k i j := by
      rw [R.privateExact]
      exact printedPairFilled_splitPrivate_false M hc x y z w k hPre
    have hR : P.privatePart true=false ↔ ∀ i,∃ j,vertexEq D y x k i j := by
      rw [R.privateExact]
      exact (printedPairFilled_splitPrivate_true M hc x y z w k hPre).trans (sym x y k)
    have O_L : P.occurs .leftOnly ↔ ¬PrintedPairOriginalNextCovers D k x y ∨
        ¬(∀ i,∃ j,vertexEq D x y k i j) := by
      rw [hOcc,printedPairOriginalNextCovers_iff_actual D k r rfl hlt p e x y]
      exact printedPairFilled_leftOnly_iff M hc E x y z w r k rfl hlt p e hPre 0 q hPar
    have O_R : P.occurs .rightOnly ↔ ¬PrintedPairOriginalNextCovers D k y x ∨
        ¬(∀ i,∃ j,vertexEq D y x k i j) := by
      rw [hOcc,printedPairOriginalNextCovers_iff_actual D k r rfl hlt p e y x]
      exact printedPairFilled_rightOnly_iff M hc E x y z w r k rfl hlt p e hPre 0 q hPar
    refine ⟨P,F,?_,R⟩
    rw [propext (iff_true_intro ht)]
    exact pairOriginal_flags_classify P _ _ _ _ hL hR O_L O_R
  · have hTy : printedPairOriginalType D k x y=printedTerminalPairType D k X Y := by
      rw [pairType_terminal_iff S hc k ht x y]
      unfold printedTerminalPairType
      have R : (∀ j,∃ i,vertexEq D X Y k i j) ↔ (∀ j,∃ i,vertexEq D x y k i j) :=
        (sym X Y k).trans (RR.trans (sym x y k).symm)
      rw [propext LL,propext R]
    obtain ⟨P,F,hN,hRB⟩ := printedConcreteCorpus_terminal_pair_typed M hc tag E Q T hT k ht X Y hp hDX
    refine ⟨P,F,?_,hRB⟩
    change P=(printedPairOriginalType D k x y).canonicalWindow (k.1+1<a) ∨
      P=((printedPairOriginalType D k x y).canonicalWindow (k.1+1<a)).reverseSides
    rw [hTy]
    exact hN

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_canonical_readback
