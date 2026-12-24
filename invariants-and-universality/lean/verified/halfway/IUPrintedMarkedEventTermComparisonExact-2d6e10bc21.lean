import IUPrintedMarkedEventPartitionFieldExact
import IUPrintedMarkedPartitionMasks
import Mathlib.Data.Fintype.Sum

open Set Function
open scoped Classical

namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w z
variable {Z : Type u} {K : Type v} [MeasurableSpace Z] [StandardBorelSpace Z] [Countable K]
variable (A : Z → Set FairTape) (hA : MeasurableSet {p : Z × FairTape | p.2 ∈ A p.1})

def eventMaskCompl (p : Z × CantorMask) : CantorMask := p.2.compl

omit [StandardBorelSpace Z] in
theorem measurable_eventMaskCompl : Measurable (eventMaskCompl (Z:=Z)) :=
  (BooleanMaskCode.measurable_code_compl measurable_markedCantor_lt measurable_markedCantor_lt).comp
    measurable_snd

theorem eventMaskCompl_read (z : Z) (p : CantorMask) :
    (eventCodeSemantics A hA).read z (eventMaskCompl (z,p)) =
      ((eventCodeSemantics A hA).read z p)ᶜ :=
  BooleanMaskCode.asSet_compl (markedEventTable A z) p

/-- Put the requested labels on the two true Boolean cells of the fiber. -/
def eventMask (e : ℕ → K) (he : Surjective e) (yes no : K) (z : Z) (p : CantorMask) :
    EventPartitionFiber A hA e z :=
  partitionMask (eventCodeOps A hA) eventMaskCompl (eventCodeSemantics A hA)
    (eventMaskCompl_read A hA) e he yes no z p

theorem eventMask_read (e : ℕ → K) (he : Surjective e) (yes no : K) (z : Z) (p : CantorMask)
    (x : Point MarkedCantor MarkedCantor) :
    partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e z (eventMask A hA e he yes no z p) x =
      (if x ∈ p.asSet (markedEventTable A z) then yes else no) :=
  partitionMask_read (eventCodeOps A hA) eventMaskCompl (eventCodeSemantics A hA)
    (eventMaskCompl_read A hA) e he yes no z p x

theorem measurable_eventMaskRaw (e : ℕ → K) (he : Surjective e) (yes no : K) :
    Measurable (fun p : Z × CantorMask => (eventMask A hA e he yes no p.1 p.2).val) :=
  partitionMaskRaw_measurable (eventCodeOps A hA) eventMaskCompl measurable_eventMaskCompl yes no

section Term
variable {I : Type w} {J : Type z} [Fintype I] [Fintype J]
variable (e : ℕ → K) (he : Surjective e)
variable (a b : I → K) (c d : J → K) (t : (I → K) → (J → K) → K)

/-- First bank consists of the actual row mark tuple. The second bank is the
column-mark tuple or the same constant column tuple, as in the printed test. -/
def eventTermArgs (test : Bool) (z : Z) (x y : MarkedCantor) :
    I ⊕ J → EventPartitionFiber A hA e z :=
  Sum.elim (fun i => eventMask A hA e he (b i) (a i) z (BooleanMaskCode.row x))
    (fun j => if test then eventMask A hA e he (d j) (c j) z (BooleanMaskCode.column y)
      else eventMask A hA e he (c j) (c j) z BooleanMaskCode.zero)

def eventTermOutput (test : Bool) (z : Z) (x y : MarkedCantor) : EventPartitionFiber A hA e z :=
  partitionOperation (eventCodeOps A hA) (eventCodeSemantics A hA) e he
    (fun f => t (f ∘ Sum.inl) (f ∘ Sum.inr)) z (eventTermArgs A hA e he a b c d test z x y)

def eventRawArgs (test : Bool) (z : Z) (x y : MarkedCantor) : I ⊕ J → K → CantorMask :=
  Sum.elim (fun i => partitionMaskRaw (eventCodeOps A hA) eventMaskCompl (b i) (a i) z
      (BooleanMaskCode.row x))
    (fun j => if test then partitionMaskRaw (eventCodeOps A hA) eventMaskCompl (d j) (c j) z
        (BooleanMaskCode.column y)
      else partitionMaskRaw (eventCodeOps A hA) eventMaskCompl (c j) (c j) z BooleanMaskCode.zero)

omit [Fintype I] [Fintype J] in
theorem eventTermArgs_raw (test : Bool) (z : Z) (x y : MarkedCantor) (i : I ⊕ J) :
    (eventTermArgs A hA e he a b c d test z x y i).val = eventRawArgs A hA a b c d test z x y i := by
  cases i with
  | inl i => rfl
  | inr j => cases test <;> rfl

theorem eventTermOutput_raw (test : Bool) (z : Z) (x y : MarkedCantor) :
    (eventTermOutput A hA e he a b c d t test z x y).val =
      partitionLift (eventCodeOps A hA) e (fun f : I ⊕ J → K => t (f ∘ Sum.inl) (f ∘ Sum.inr))
        z (eventRawArgs A hA a b c d test z x y) := by
  exact congrArg
    (partitionLift (eventCodeOps A hA) e (fun f : I ⊕ J → K => t (f ∘ Sum.inl) (f ∘ Sum.inr)) z)
    (funext (eventTermArgs_raw A hA e he a b c d test z x y))

omit [Fintype I] [Fintype J] in
set_option maxHeartbeats 450000 in
theorem measurable_eventRawArgs (test : Bool) :
    Measurable (fun p : Z × (MarkedCantor × MarkedCantor) =>
      eventRawArgs A hA a b c d test p.1 p.2.1 p.2.2) := by
  let X := Z × (MarkedCantor × MarkedCantor)
  have hz : Measurable (Prod.fst : X → Z) := measurable_fst
  have hx : Measurable (fun p : X => p.2.1) := measurable_snd.fst
  have hy : Measurable (fun p : X => p.2.2) := measurable_snd.snd
  have hm (v w : K) : Measurable (fun p : Z × CantorMask =>
      partitionMaskRaw (eventCodeOps A hA) eventMaskCompl v w p.1 p.2) :=
    partitionMaskRaw_measurable (eventCodeOps A hA) eventMaskCompl measurable_eventMaskCompl v w
  apply measurable_pi_iff.2
  intro i
  cases i with
  | inl j =>
    change Measurable ((fun p : Z × CantorMask =>
      partitionMaskRaw (eventCodeOps A hA) eventMaskCompl (b j) (a j) p.1 p.2) ∘
      (fun x : X => (x.1, BooleanMaskCode.row x.2.1)))
    exact (hm (b j) (a j)).comp (hz.prodMk (measurable_cantor_row.comp hx))
  | inr j =>
    cases test
    · change Measurable ((fun p : Z × CantorMask =>
        partitionMaskRaw (eventCodeOps A hA) eventMaskCompl (c j) (c j) p.1 p.2) ∘
        (fun x : X => (x.1, BooleanMaskCode.zero)))
      have mz : Measurable (fun _ : X => (BooleanMaskCode.zero : CantorMask)) := measurable_const
      exact (hm (c j) (c j)).comp (hz.prodMk mz)
    · change Measurable ((fun p : Z × CantorMask =>
        partitionMaskRaw (eventCodeOps A hA) eventMaskCompl (d j) (c j) p.1 p.2) ∘
        (fun x : X => (x.1, BooleanMaskCode.column x.2.2)))
      exact (hm (d j) (c j)).comp (hz.prodMk (measurable_cantor_column.comp hy))

theorem measurable_eventTermOutput (test : Bool) :
    Measurable (fun p : Z × (MarkedCantor × MarkedCantor) =>
      (eventTermOutput A hA e he a b c d t test p.1 p.2.1 p.2.2).val) := by
  let v (f : I ⊕ J → K) : K := t (f ∘ Sum.inl) (f ∘ Sum.inr)
  have m : Measurable (fun p : Z × ((I ⊕ J) → K → CantorMask) =>
      partitionLift (eventCodeOps A hA) e v p.1 p.2) :=
    partitionLift_measurable (eventCodeOps A hA) e v
  have hz : Measurable (Prod.fst : Z × (MarkedCantor × MarkedCantor) → Z) := measurable_fst
  have hEq : (fun p : Z × (MarkedCantor × MarkedCantor) =>
      (eventTermOutput A hA e he a b c d t test p.1 p.2.1 p.2.2).val) =
      ((fun p : Z × ((I ⊕ J) → K → CantorMask) =>
        partitionLift (eventCodeOps A hA) e v p.1 p.2) ∘
          (fun p => (p.1,eventRawArgs A hA a b c d test p.1 p.2.1 p.2.2))) :=
    funext (fun p => eventTermOutput_raw A hA e he a b c d t test p.1 p.2.1 p.2.2)
  rw [hEq]
  exact m.comp (hz.prodMk (measurable_eventRawArgs A hA a b c d test))

theorem eventTermOutput_read (test : Bool) (z : Z) (x y : MarkedCantor)
    (p : Point MarkedCantor MarkedCantor) :
    partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e z
      (eventTermOutput A hA e he a b c d t test z x y) p =
      t (fun i => if p ∈ (BooleanMaskCode.row x).asSet (markedEventTable A z) then b i else a i)
        (fun j => if test ∧ p ∈ (BooleanMaskCode.column y).asSet (markedEventTable A z)
          then d j else c j) := by
  unfold eventTermOutput
  rw [partitionOperation_read]
  apply congrArg₂ t
  · funext i
    exact eventMask_read A hA e he (b i) (a i) z (BooleanMaskCode.row x) p
  · funext j
    cases test
    · change partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e z
          (eventMask A hA e he (c j) (c j) z BooleanMaskCode.zero) p = _
      rw [eventMask_read]
      simp
    · change partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e z
          (eventMask A hA e he (d j) (c j) z (BooleanMaskCode.column y)) p = _
      rw [eventMask_read]
      simp

/-- Comparison in the literal field: the term uses a fixed constant column
on one side, and the actual two-cell column mark on the other. -/
def eventTermComparison (z : Z) (x y : MarkedCantor) : Prop :=
  (eventTermOutput A hA e he a b c d t true z x y).val ≠
    (eventTermOutput A hA e he a b c d t false z x y).val

theorem measurable_eventTermComparison :
    Measurable (fun p : Z × (MarkedCantor × MarkedCantor) =>
      eventTermComparison A hA e he a b c d t p.1 p.2.1 p.2.2) := by
  have m := (Measurable.forall fun k =>
    ((measurable_pi_apply k).comp (measurable_eventTermOutput A hA e he a b c d t true)).eq
      ((measurable_pi_apply k).comp (measurable_eventTermOutput A hA e he a b c d t false))).not
  convert m using 1
  funext p
  exact propext (not_congr ⟨fun h i => congrFun h i,fun h=>funext h⟩)

/-- Exact book readout for any actual interacting finitary term. This is an
inequality of displayed finite partition elements, not an abstract analyzer
assumed to behave correctly. -/
theorem eventTermComparison_iff
    (h₀ : t a c = t a d) (h₁ : t b c ≠ t b d) (z : Z) (x y : MarkedCantor) :
    eventTermComparison A hA e he a b c d t z x y ↔
      xorDifference (ofLex x, ofLex y) ∈ A z := by
  let D := markedEventTable A z
  let U := (BooleanMaskCode.row x).asSet D
  let V := (BooleanMaskCode.column y).asSet D
  let E₁ := eventTermOutput A hA e he a b c d t true z x y
  let E₀ := eventTermOutput A hA e he a b c d t false z x y
  let read := partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e z
  have hU : U = MarkedTable.row D x := BooleanMaskCode.asSet_row D x
  have hV : V = MarkedTable.column y := BooleanMaskCode.asSet_column D y
  have occ : (U ∩ V).Nonempty ↔ xorDifference (ofLex x, ofLex y) ∈ A z := by
    rw [hU,hV,actual_table_mask,markedEventTable_eq_true]
  have r₁ (p : Point MarkedCantor MarkedCantor) :
      read E₁ p = t (fun i=>if p∈U then b i else a i) (fun j=>if p∈V then d j else c j) := by
    simpa only [true_and] using eventTermOutput_read A hA e he a b c d t true z x y p
  have r₀ (p : Point MarkedCantor MarkedCantor) :
      read E₀ p = t (fun i=>if p∈U then b i else a i) c := by
    simpa only [Bool.false_eq_true, false_and, ite_false] using eventTermOutput_read A hA e he a b c d t false z x y p
  change E₁.val ≠ E₀.val ↔ _
  rw [← occ]
  constructor
  · intro hh
    by_contra h
    apply hh
    apply congrArg Subtype.val
    apply partitionRead_injective (eventCodeOps A hA) (eventCodeSemantics A hA) e z
    funext p
    change read E₁ p = read E₀ p
    rw [r₁,r₀]
    by_cases hu : p ∈ U <;> by_cases hv : p ∈ V
    · exact False.elim (h ⟨p,hu,hv⟩)
    · simp only [ite_eq_left hu,ite_eq_right hv]
    · simpa only [ite_eq_right hu,ite_eq_left hv] using h₀.symm
    · simp only [ite_eq_right hu,ite_eq_right hv]
  · rintro ⟨p,hu,hv⟩ e'
    have H := congrFun (congrArg read (Subtype.ext e')) p
    rw [r₁,r₀] at H
    exact h₁ (by simpa only [ite_eq_left hu,ite_eq_left hv] using H.symm)

end Term
end
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.measurable_eventTermOutput
#print axioms InvariantsUniversality.MarkedTable.measurable_eventTermComparison
#print axioms InvariantsUniversality.MarkedTable.eventTermComparison_iff
