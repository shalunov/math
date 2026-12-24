import IUPrintedMarkedTableTagPullbackStock

open Set Function
open scoped Classical
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section

universe u v w

abbrev MarkedEventTag (Z : Type u) := Z × MarkedCantor

section Host
variable {Z : Type u} [MeasurableSpace Z] [StandardBorelSpace Z]
  [LinearOrder (MarkedEventTag Z)]
  (mlt : Measurable (fun p : MarkedEventTag Z × MarkedEventTag Z => p.1<p.2))
  (A : Z → Set FairTape) (mA : MeasurableSet {p : Z × FairTape | p.2∈A p.1})

abbrev MarkedEventTagMask (Z : Type u) [LinearOrder (MarkedEventTag Z)] :=
  BooleanMaskCode (MarkedEventTag Z) (MarkedEventTag Z)

abbrev MarkedEventTagPoint (Z : Type u) := Point (MarkedEventTag Z) (MarkedEventTag Z)

omit [LinearOrder (MarkedEventTag Z)] in
include mA in
private theorem taggedEventTable_measurable :
    Measurable (fun p : Unit × (MarkedEventTag Z × MarkedEventTag Z) =>
      markedTagTable (markedEventTable A) p.2.1 p.2.2) :=
  (measurable_markedTagTable (measurable_markedEventTable A mA)).comp measurable_snd

set_option maxHeartbeats 1500000 in
def taggedEventCodeOps : PartitionCodeOps Unit (MarkedEventTagMask Z) where
  zero := BooleanMaskCode.zero
  one := BooleanMaskCode.one
  meet := fun p => p.2.1.meet (markedTagTable (markedEventTable A)) p.2.2
  join := fun p => p.2.1.join (markedTagTable (markedEventTable A)) p.2.2
  mmeet := BooleanMaskCode.measurable_code_meet (D:=fun (_ : Unit)=>markedTagTable (markedEventTable A)) mlt mlt
    (taggedEventTable_measurable A mA)
  mjoin := BooleanMaskCode.measurable_code_join (D:=fun (_ : Unit)=>markedTagTable (markedEventTable A)) mlt mlt
    (taggedEventTable_measurable A mA)

def taggedEventCodeSemantics :
    PartitionCodeSemantics (Ω:=MarkedEventTagPoint Z) (taggedEventCodeOps mlt A mA) where
  read := fun _ p=>p.asSet (markedTagTable (markedEventTable A))
  injective_read := fun _=>BooleanMaskCode.asSet_inj _
  read_zero := fun _=>BooleanMaskCode.asSet_zero _
  read_one := fun _=>BooleanMaskCode.asSet_one _
  read_meet := fun _=>BooleanMaskCode.asSet_meet _
  read_join := fun _=>BooleanMaskCode.asSet_join _

variable [MeasurableEq (MarkedEventTagMask Z)]
variable {K : Type v} [Countable K] (e : ℕ → K) (he : Surjective e)

abbrev TaggedEventPower := PartitionArrays (taggedEventCodeOps mlt A mA) e ()

omit [MeasurableEq (MarkedEventTagMask Z)] in
theorem standardBorel_taggedEventPower : StandardBorelSpace (TaggedEventPower mlt A mA e) := by
  let _ : StandardBorelSpace (MarkedEventTagMask Z) := standardBorel_canonicalCodes mlt mlt
  exact standardBorel_partitionArrays _ e ()

abbrev eventPowerRead (z : Z) := partitionRead (eventCodeOps A mA) (eventCodeSemantics A mA) e z

abbrev taggedPowerRead :=
  partitionRead (taggedEventCodeOps mlt A mA) (taggedEventCodeSemantics mlt A mA) e ()

omit [MeasurableEq (MarkedEventTagMask Z)] in
private theorem taggedEventFiber_set (z : Z) (p : EventPartitionFiber A mA e z) (k : K) :
    (taggedEventCodeSemantics mlt A mA).read () ((p.val k).markedTag z) =
      {x | eventPowerRead A mA e z p (markedTagPoint z x)=k} := by
  rw [show (taggedEventCodeSemantics mlt A mA).read () ((p.val k).markedTag z) =
    ((p.val k).markedTag z).asSet (markedTagTable (markedEventTable A)) from rfl]
  rw [BooleanMaskCode.markedTag_asSet]
  ext x
  exact partitionRead_iff _ (eventCodeSemantics A mA) e z p (markedTagPoint z x) k

include he in
def taggedEventEmbed (z : Z) (p : EventPartitionFiber A mA e z) :
    TaggedEventPower mlt A mA e := by
  refine ⟨fun k=>(p.val k).markedTag z,partition_valid_of_read_fibers _
    (taggedEventCodeSemantics mlt A mA) e he () _ (eventPowerRead A mA e z p ∘ markedTagPoint z) ?_ ?_⟩
  · apply (partition_read_finiteRange (eventCodeOps A mA) (eventCodeSemantics A mA) e z p _
      (partitionRead_mem (eventCodeOps A mA) (eventCodeSemantics A mA) e z p)).subset
    rintro k ⟨x,rfl⟩
    exact ⟨markedTagPoint z x,rfl⟩
  · exact taggedEventFiber_set mlt A mA e z p

theorem taggedEventEmbed_read (z : Z) (p : EventPartitionFiber A mA e z) (x : MarkedEventTagPoint Z) :
    taggedPowerRead mlt A mA e (taggedEventEmbed mlt A mA e he z p) x =
      eventPowerRead A mA e z p (markedTagPoint z x) := by
  apply (partitionRead_iff _ _ e () _ x _).1
  change x ∈ (taggedEventCodeSemantics mlt A mA).read ()
    ((p.val (eventPowerRead A mA e z p (markedTagPoint z x))).markedTag z)
  rw [taggedEventFiber_set]
  exact rfl

theorem taggedEventEmbed_injective (z : Z) :
    Injective (taggedEventEmbed mlt A mA e he z) := by
  intro p q h
  apply partitionRead_injective (eventCodeOps A mA) (eventCodeSemantics A mA) e z
  funext x
  obtain ⟨y,rfl⟩ := markedTagPoint_surjective z x
  change eventPowerRead A mA e z p (markedTagPoint z y)=eventPowerRead A mA e z q (markedTagPoint z y)
  rw [← taggedEventEmbed_read mlt A mA e he z p,← taggedEventEmbed_read mlt A mA e he z q,h]

include he in
def taggedEventFieldEmbed (p : EventPartitionField A mA e) : TaggedEventPower mlt A mA e :=
  taggedEventEmbed mlt A mA e he p.val.1 ⟨p.val.2,p.property⟩

theorem measurable_taggedEventFieldEmbed : Measurable (taggedEventFieldEmbed mlt A mA e he) := by
  have m : Measurable (Subtype.val : EventPartitionField A mA e → Z × (K → CantorMask)) :=
    measurable_subtype_coe
  exact (measurable_pi_iff.2 fun k=>(measurable_markedTagMask mlt mlt).comp
    (m.fst.prodMk ((measurable_pi_apply k).comp m.snd))).subtype_mk

/-- All native finitary operations are preserved, including nullary
ones. In particular the target is a subpower of the original algebra
under its actual pointwise value functions. -/
theorem taggedEventEmbed_preserves {I : Type w} [Fintype I] (op : (I → K) → K)
    (z : Z) (p : I → EventPartitionFiber A mA e z) :
    taggedEventEmbed mlt A mA e he z
      (partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he op z p) =
    partitionOperation (taggedEventCodeOps mlt A mA) (taggedEventCodeSemantics mlt A mA)
      e he op () (fun i=>taggedEventEmbed mlt A mA e he z (p i)) := by
  apply partitionRead_injective (taggedEventCodeOps mlt A mA) (taggedEventCodeSemantics mlt A mA) e ()
  funext x
  calc
    _ = eventPowerRead A mA e z
        (partitionOperation (eventCodeOps A mA) (eventCodeSemantics A mA) e he op z p)
        (markedTagPoint z x) := taggedEventEmbed_read mlt A mA e he z _ x
    _ = op (fun i=>eventPowerRead A mA e z (p i) (markedTagPoint z x)) :=
      partitionOperation_read _ _ e he op z p _
    _ = op (fun i=>taggedPowerRead mlt A mA e (taggedEventEmbed mlt A mA e he z (p i)) x) := by
      congr 1
      funext i
      exact (taggedEventEmbed_read mlt A mA e he z (p i) x).symm
    _ = _ := (partitionOperation_read _ _ e he op () _ x).symm

end Host

#print axioms standardBorel_taggedEventPower
#print axioms measurable_taggedEventFieldEmbed
#print axioms taggedEventEmbed_injective
#print axioms taggedEventEmbed_preserves

end
end InvariantsUniversality.MarkedTable
