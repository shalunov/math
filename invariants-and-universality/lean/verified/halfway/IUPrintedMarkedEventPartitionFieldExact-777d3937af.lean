import IUPrintedMarkedTableCantorEventsExact
import IUPrintedMarkedPartitionCore

open Set Function

namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

universe u v w

instance : StandardBorelSpace CantorMask := standardBorel_cantorMask

section Field
variable {Z : Type u} {K : Type v} [MeasurableSpace Z] [StandardBorelSpace Z] [Countable K]
variable (A : Z → Set FairTape) (hA : MeasurableSet {p : Z × FairTape | p.2 ∈ A p.1})

/-- All event fibers use the same actual marked Boolean-code carrier; only
their right-coordinate table evaluations, and thus meet and join, vary. -/
noncomputable def eventCodeOps : PartitionCodeOps Z CantorMask where
  zero := BooleanMaskCode.zero
  one := BooleanMaskCode.one
  meet := fun p=>p.2.1.meet (markedEventTable A p.1) p.2.2
  join := fun p=>p.2.1.join (markedEventTable A p.1) p.2.2
  mmeet := BooleanMaskCode.measurable_code_meet measurable_markedCantor_lt
    measurable_markedCantor_lt (measurable_markedEventTable A hA)
  mjoin := BooleanMaskCode.measurable_code_join measurable_markedCantor_lt
    measurable_markedCantor_lt (measurable_markedEventTable A hA)

noncomputable def eventCodeSemantics :
    PartitionCodeSemantics (Ω:=Point MarkedCantor MarkedCantor) (eventCodeOps A hA) where
  read := fun z p=>p.asSet (markedEventTable A z)
  injective_read := fun z=>BooleanMaskCode.asSet_inj (markedEventTable A z)
  read_zero := fun z=>BooleanMaskCode.asSet_zero (markedEventTable A z)
  read_one := fun z=>BooleanMaskCode.asSet_one (markedEventTable A z)
  read_meet := fun z=>BooleanMaskCode.asSet_meet (markedEventTable A z)
  read_join := fun z=>BooleanMaskCode.asSet_join (markedEventTable A z)

abbrev EventPartitionFiber (e : ℕ → K) (z : Z) := PartitionArrays (eventCodeOps A hA) e z

/-- The actual measurable total field of finite Boolean-power partitions. -/
abbrev EventPartitionField (e : ℕ → K) :=
  {p : Z × (K → CantorMask) // partitionGloballyValid (eventCodeOps A hA) e p.1 p.2}

theorem standardBorel_eventPartitionField (e : ℕ → K) :
    StandardBorelSpace (EventPartitionField A hA e) := by
  exact (partitionGloballyValid_measurable (eventCodeOps A hA) e).standardBorel

theorem eventPartitionRead_range_iff (e : ℕ → K) (he : Surjective e)
    (z : Z) (f : Point MarkedCantor MarkedCantor → K) :
    f ∈ range (partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e z) ↔
      (range f).Finite ∧ ∀ k, {x | f x = k} ∈ algebra (markedEventTable A z) := by
  rw [partitionRead_range_iff _ _ e he]
  have hSet : range ((eventCodeSemantics A hA).read z) =
      {p | p ∈ algebra (markedEventTable A z)} := by
    ext p
    exact ⟨fun ⟨q,hq⟩=> hq ▸ q.asSet_mem _,fun h=>BooleanMaskCode.asSet_surj _ p h⟩
  rw [hSet]
  rfl

section Arity
variable {I : Type w} [Fintype I]

abbrev EventPartitionInputs (e : ℕ → K) :=
  {p : Z × (I → K → CantorMask) //
    ∀ i, partitionGloballyValid (eventCodeOps A hA) e p.1 (p.2 i)}

noncomputable def eventFieldOperation (e : ℕ → K) (he : Surjective e) (op : (I → K) → K)
    (p : EventPartitionInputs A hA (I:=I) e) : EventPartitionField A hA e :=
  ⟨(p.1.1,partitionLift (eventCodeOps A hA) e op p.1.1 p.1.2),
    partitionLift_valid (eventCodeOps A hA) (eventCodeSemantics A hA) e he op p.1.1
      (fun i=>⟨p.1.2 i,p.property i⟩)⟩

theorem measurable_eventFieldOperation (e : ℕ → K) (he : Surjective e) (op : (I → K) → K) :
    Measurable (eventFieldOperation A hA e he op) := by
  have m : Measurable (Subtype.val : EventPartitionInputs A hA (I:=I) e → Z × (I → K → CantorMask)) :=
    measurable_subtype_coe
  exact (m.fst.prodMk ((partitionLift_measurable (eventCodeOps A hA) e op).comp m)).subtype_mk

theorem eventFieldOperation_reads (e : ℕ → K) (he : Surjective e) (op : (I → K) → K)
    (p : EventPartitionInputs A hA (I:=I) e) (x : Point MarkedCantor MarkedCantor) :
    partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e p.1.1
        ⟨(eventFieldOperation A hA e he op p).1.2,(eventFieldOperation A hA e he op p).property⟩ x =
      op (fun i=>partitionRead (eventCodeOps A hA) (eventCodeSemantics A hA) e p.1.1
        ⟨p.1.2 i,p.property i⟩ x) :=
  partitionOperation_read (eventCodeOps A hA) (eventCodeSemantics A hA) e he op p.1.1
    (fun i=>⟨p.1.2 i,p.property i⟩) x

end Arity
end Field
end InvariantsUniversality.MarkedTable

#print axioms InvariantsUniversality.MarkedTable.standardBorel_eventPartitionField
#print axioms InvariantsUniversality.MarkedTable.eventPartitionRead_range_iff
#print axioms InvariantsUniversality.MarkedTable.measurable_eventFieldOperation
#print axioms InvariantsUniversality.MarkedTable.eventFieldOperation_reads
