import IUPrintedComparableTaggedChunksStock
import IUPrintedErasureExpansionSyntaxStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}} {r : Rank b} {Z : Type v} {A : Type w}

abbrev DecorationLeaf (r : Rank b) := PlacementReference r ⊕ ℕ

def DecorationLeaf.raw (r : Rank b) : DecorationLeaf r→RawSlot b
  | .inl p=>(p.1.1,p.2)
  | .inr i=>(r,i)

def DecorationLeaf.layout : DecorationLeaf r→Option (Before r)
  | .inl p=>some p.1
  | .inr _=>none

abbrev DecorationRequest (A : Type w) (r : Rank b) := A×List (DecorationLeaf r)

structure DecorationData (b : Ordinal.{u}) (Z : Type v) (A : Type w) where
  underlying : Z→RawPlacementPresentation b
  sign : Z→A→List (RawSlot b)→Bool

def plainSlot (i : ℕ) : ℕ := Equiv.natSumNatEquivNat (.inl i)

variable [Countable (Rank b)] [Countable A] [Nonempty A]

def requestOfNat (r : Rank b) : ℕ→DecorationRequest A r :=
  let : Nonempty (DecorationRequest A r) := ⟨(Classical.choice inferInstance,[])⟩
  (exists_surjective_nat (DecorationRequest A r)).choose

theorem requestOfNat_surj (r : Rank b) : Surjective (@requestOfNat b A _ _ _ r) :=
  let : Nonempty (DecorationRequest A r) := ⟨(Classical.choice inferInstance,[])⟩
  (exists_surjective_nat (DecorationRequest A r)).choose_spec

def decorationRole (r : Rank b) (i : ℕ) : ℕ⊕DecorationRequest A r :=
  (Equiv.natSumNatEquivNat.symm i).map id (requestOfNat r)

theorem decorationRole_plain (r : Rank b) (i : ℕ) :
    @decorationRole b A _ _ _ r (plainSlot i)=.inl i := by
  simp [decorationRole,plainSlot]

theorem decorationRole_flag (r : Rank b) (a : DecorationRequest A r) :
    ∃ i, decorationRole r i=.inr a := by
  obtain ⟨n,hn⟩ := requestOfNat_surj r a
  exact ⟨Equiv.natSumNatEquivNat (.inr n),by simp [decorationRole,hn]⟩

omit [Nonempty A] in
def flagHeader (a : A) (layout : List (Option (Before r))) (s : Bool) : ℕ :=
  ((Countable.exists_injective_nat (A×List (Option (Before r))×Bool)).choose (a,layout,s)).succ

omit [Nonempty A] in
theorem flagHeader_eq_iff (a a' : A) (l m : List (Option (Before r))) (s t : Bool) :
    flagHeader a l s=flagHeader a' m t ↔ a=a' ∧ l=m ∧ s=t := by
  have inj := (Countable.exists_injective_nat (A×List (Option (Before r))×Bool)).choose_spec
  exact ⟨fun h=>by
    have he := inj (Nat.succ.inj h)
    exact ⟨(Prod.mk.inj he).1,Prod.mk.inj (Prod.mk.inj he).2⟩,
    fun ⟨rfl,rfl,rfl⟩=>rfl⟩

omit [Nonempty A] in
theorem flagHeader_pos (a : A) (l : List (Option (Before r))) (s : Bool) : 0<flagHeader a l s :=
  Nat.succ_pos _

variable (K : DecorationData b Z A)

omit [Countable (Rank b)] [Countable A] [Nonempty A] in
def mainChunk (z : Z) (r : Rank b) (i : ℕ) : DecorationRow r :=
  redirectChunk (fun _ i=>plainSlot i) (K.underlying z r i)

omit [Countable (Rank b)] [Countable A] [Nonempty A] in
def flagLeafChunk (z : Z) (r : Rank b) : Option (DecorationLeaf r)→DecorationRow r
  | none=>emptyChunk
  | some (.inl (q,i))=>singletonChunk (0,[(q,plainSlot i)])
  | some (.inr i)=>mainChunk K z r i

omit [Nonempty A] in
def roleChunks (z : Z) (r : Rank b) : (ℕ⊕DecorationRequest A r)→ℕ→DecorationRow r
  | .inl _,0=>singletonChunk (0,[])
  | .inl i,1=>mainChunk K z r i
  | .inl _,_+2=>emptyChunk
  | .inr a,0=>singletonChunk
    (flagHeader a.1 (a.2.map DecorationLeaf.layout) (K.sign z a.1 (a.2.map (DecorationLeaf.raw r))),[])
  | .inr a,n+1=>flagLeafChunk K z r a.2[n]?

def decoratedRaw (z : Z) : RawPlacementPresentation b :=
  fun r i=>taggedChunks (roleChunks K z r (decorationRole r i))

section Measurability
variable [MeasurableSpace Z]

omit [Countable A] [Nonempty A] in
theorem mainChunk_measurable (hK : Measurable K.underlying)
    (r : Rank b) (i : ℕ) (P : PlacementRecord r) :
    Measurable (fun z=>mainChunk K z r i P) := by
  apply measurable_decide_row
  apply measurableSet_exists_countable_readout
  intro Q
  by_cases h : rewriteRecord (fun _ i=>plainSlot i) Q=P
  · simpa only [h,and_true] using raw_record_read_measurable hK r i Q
  · simp [h]

theorem decoratedRaw_measurable (hBase : Measurable K.underlying)
    (hSign : ∀ a l,Measurable (fun z=>K.sign z a l)) : Measurable (decoratedRaw K) := by
  refine Measurable.of_eval fun r=>Measurable.of_eval fun i=>Measurable.of_eval fun P=>?_
  let n := P.1.unpair.1
  let Q : PlacementRecord r := (P.1.unpair.2,P.2)
  let v := @decorationRole b A _ _ _ r i
  change Measurable fun z=>roleChunks K z r v n Q
  cases v with
  | inl i =>
    cases n with
    | zero => exact measurable_const
    | succ n =>
      cases n with
      | zero => exact mainChunk_measurable K hBase _ _ _
      | succ n => exact measurable_const
  | inr a =>
    cases n with
    | zero =>
      change Measurable fun z=>singletonChunk (flagHeader a.1 (a.2.map DecorationLeaf.layout)
        (K.sign z a.1 (a.2.map (DecorationLeaf.raw r))),[]) Q
      exact (measurable_of_countable (fun s : Bool=>
        singletonChunk (flagHeader a.1 (a.2.map DecorationLeaf.layout) s,[]) Q)).comp (hSign _ _)
    | succ n =>
      change Measurable fun z=>flagLeafChunk K z r a.2[n]? Q
      cases a.2[n]? with
      | none => exact measurable_const
      | some q =>
        cases q
        · exact measurable_const
        · exact mainChunk_measurable K hBase _ _ _

end Measurability
end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.decoratedRaw_measurable
