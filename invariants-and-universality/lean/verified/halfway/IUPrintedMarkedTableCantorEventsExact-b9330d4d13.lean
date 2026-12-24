module

public import IUPrintedMarkedTableBooleanCodeSemanticsExact
public import PrintedSimultaneousImprovement

@[expose] public section

open Set Function

namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

universe u
abbrev CantorMask := BooleanMaskCode MarkedCantor MarkedCantor

/-- The literal family of interaction tables from the printed XOR tests.
Only the right-coordinate evaluation varies with the parameter. -/
noncomputable def markedEventTable {Z : Type u} (A : Z → Set FairTape)
    (z : Z) (x y : MarkedCantor) : Bool := by
  classical
  exact decide (xorDifference (ofLex x, ofLex y) ∈ A z)

theorem markedEventTable_eq_true {Z : Type u} (A : Z → Set FairTape)
    (z : Z) (x y : MarkedCantor) :
    markedEventTable A z x y = true ↔ xorDifference (ofLex x, ofLex y) ∈ A z := by
  classical
  simp [markedEventTable]

theorem measurable_markedEventTable {Z : Type u} [MeasurableSpace Z] (A : Z → Set FairTape)
    (hA : MeasurableSet {p : Z × FairTape | p.2 ∈ A p.1}) :
    Measurable (fun p : Z × (MarkedCantor × MarkedCantor) => markedEventTable A p.1 p.2.1 p.2.2) := by
  classical
  have h : Measurable (fun p : Z × (MarkedCantor × MarkedCantor) =>
      (p.1, xorDifference (ofLex p.2.1,ofLex p.2.2))) :=
    measurable_fst.prodMk (measurable_xorDifference.comp measurable_snd)
  have H : Measurable (fun p : Z × (MarkedCantor × MarkedCantor) =>
      if xorDifference (ofLex p.2.1,ofLex p.2.2) ∈ A p.1 then true else false) :=
    measurable_const.ite (hA.preimage h) measurable_const
  convert H using 1
  funext p
  by_cases e : xorDifference (ofLex p.2.1,ofLex p.2.2) ∈ A p.1 <;> simp [markedEventTable,e]

theorem standardBorel_cantorMask : StandardBorelSpace CantorMask :=
  standardBorel_canonicalCodes measurable_markedCantor_lt measurable_markedCantor_lt

/-- The actual row and column marks, independent of the table parameter. -/
theorem measurable_cantor_row : Measurable (BooleanMaskCode.row (R:=MarkedCantor) (C:=MarkedCantor)) :=
  BooleanMaskCode.measurable_row measurable_markedCantor_lt measurable_markedCantor_lt

theorem measurable_cantor_column :
    Measurable (BooleanMaskCode.column (R:=MarkedCantor) (C:=MarkedCantor)) :=
  BooleanMaskCode.measurable_column measurable_markedCantor_lt measurable_markedCantor_lt

/-- This exact meet is nonzero precisely on the tested set of XOR labels.
No measure-class change of a mark or of its parameter is made. -/
theorem markedEventTable_exact_mask {Z : Type u} (A : Z → Set FairTape)
    (z : Z) (x y : MarkedCantor) :
    ((BooleanMaskCode.row x).meet (markedEventTable A z) (BooleanMaskCode.column y) : CantorMask) ≠
      BooleanMaskCode.zero ↔ xorDifference (ofLex x, ofLex y) ∈ A z := by
  let D := markedEventTable A z
  have e : ((BooleanMaskCode.row x).meet D (BooleanMaskCode.column y)).asSet D =
      MarkedTable.row D x ∩ MarkedTable.column y := by
    rw [BooleanMaskCode.asSet_meet,BooleanMaskCode.asSet_row,BooleanMaskCode.asSet_column]
  rw [← markedEventTable_eq_true]
  change (BooleanMaskCode.row x).meet D (BooleanMaskCode.column y) ≠ BooleanMaskCode.zero ↔
    D x y = true
  rw [← actual_table_mask]
  constructor
  · intro h
    by_contra H
    apply h
    apply BooleanMaskCode.asSet_inj D
    rw [e,BooleanMaskCode.asSet_zero]
    exact not_nonempty_iff_eq_empty.mp H
  · intro h H
    rw [H,BooleanMaskCode.asSet_zero] at e
    rw [← e] at h
    exact not_nonempty_empty h

end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.measurable_markedEventTable
#print axioms InvariantsUniversality.MarkedTable.markedEventTable_exact_mask
