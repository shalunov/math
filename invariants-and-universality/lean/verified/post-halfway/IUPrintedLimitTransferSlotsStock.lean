import IUPrintedLimitTransferAuxiliaryNamesStock
import IUPrintedLimitTransferPlainPathStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {lam : Rank b}
variable [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)]
variable {H : Set (RawPlacementPresentation b)}
variable (hS : TransferCofinal S lam) (e : S ≃o Rank c) (hLam : lam∈S)

abbrev TransferAuxAt (t : Rank c) :=
  {q : Before lam // q.1∉S ∧ (transferLocation hS e hLam q).1=t}

abbrev TransferSlotRole (t : Rank c) := ℕ ⊕ (TransferAuxAt hS e hLam t × ℕ)

def transferSlotRole (t : Rank c) : ℕ→TransferSlotRole hS e hLam t :=
  let : Nonempty (TransferSlotRole hS e hLam t) := ⟨.inl 0⟩
  (exists_surjective_nat (TransferSlotRole hS e hLam t)).choose

omit [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferSlotRole_surj (t : Rank c) : Surjective (transferSlotRole hS e hLam t) :=
  let : Nonempty (TransferSlotRole hS e hLam t) := ⟨.inl 0⟩
  (exists_surjective_nat (TransferSlotRole hS e hLam t)).choose_spec

def transferRawSlot (t : Rank c) (a : TransferSlotRole hS e hLam t) : ℕ :=
  (transferSlotRole_surj hS e hLam t a).choose

omit [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferSlotRole_raw (t : Rank c) (a : TransferSlotRole hS e hLam t) :
    transferSlotRole hS e hLam t (transferRawSlot hS e hLam t a)=a :=
  (transferSlotRole_surj hS e hLam t a).choose_spec

def transferOldSlot (t : Rank c) (i : ℕ) : ℕ := transferRawSlot hS e hLam t (.inl i)

def transferPlainSlot (t : Rank c) (i : ℕ) : ℕ := transferOldSlot hS e hLam t (plainSlot i)

def transferPathRep (q : Before lam) (i : ℕ) : ℕ :=
  let t := (transferLocation hS e hLam q).1
  if hq : q.1∈S then transferPlainSlot hS e hLam t (Nat.pair i 0)
  else transferRawSlot hS e hLam t (.inr (⟨q,hq,rfl⟩,Nat.pair i 0))

omit [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferAuxAt_before {t : Rank c} (q : TransferAuxAt hS e hLam t) :
    q.1.1<(e.symm t).1 := by
  have he : (e.symm t).1=(transferCeiling hS q.1).1 := congrArg Subtype.val
    ((congrArg e.symm q.2.2).symm.trans (e.symm_apply_apply _))
  rw [he]
  exact transferCeiling_injective_origin hS q.1 q.2.1

omit [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferAuxAt_not_target (q : TransferAuxAt hS e hLam (e ⟨lam,hLam⟩)) : False :=
  lt_irrefl _ (q.2.2 ▸ (transferLocation hS e hLam q.1).2)

def transferAuxTag (r : Rank b) : ℕ :=
  ((Countable.exists_injective_nat (Rank b)).choose r).succ

omit [Nonempty (NameFlagDescription b)] in
theorem transferAuxTag_injective : Injective (transferAuxTag (b:=b)) :=
  fun _ _ h=>(Countable.exists_injective_nat (Rank b)).choose_spec (Nat.succ.inj h)

variable (D : ErasureReaders H S)

def transferOrdinaryHeader (t : Rank c) : TransferSlotRole hS e hLam t→ℕ
  | .inl _=>0
  | .inr (q,_)=>transferAuxTag q.1.1

def transferOrdinaryCore (x : RawPlacementPresentation b) (t : Rank c) :
    TransferSlotRole hS e hLam t→DecorationRow t
  | .inl i=>redirectChunk (transferOldSlot hS e hLam) (decoratedRaw (nameDecoration e D) x t i)
  | .inr (q,i)=>redirectChunk (transferPlainSlot hS e hLam) (auxiliaryNameRow D q.2.1 e t x i)

def transferOrdinaryRow (x : RawPlacementPresentation b) (t : Rank c) (a : TransferSlotRole hS e hLam t) :
    DecorationRow t :=
  taggedChunks (fun n=>match n with
    | 0=>singletonChunk (transferOrdinaryHeader hS e hLam t a,[])
    | 1=>transferOrdinaryCore hS e hLam D x t a
    | _+2=>emptyChunk)

theorem transferOrdinaryRow_compare (x y : RawPlacementPresentation b) (t : Rank c)
    (a d : TransferSlotRole hS e hLam t)
    (V : ∀ _q : Before t,ℕ→ℕ→Prop) :
    PlacementRecord.Mutual V (transferOrdinaryRow hS e hLam D x t a)
      (transferOrdinaryRow hS e hLam D y t d) ↔
      transferOrdinaryHeader hS e hLam t a=transferOrdinaryHeader hS e hLam t d ∧
      PlacementRecord.Mutual V (transferOrdinaryCore hS e hLam D x t a)
        (transferOrdinaryCore hS e hLam D y t d) := by
  unfold transferOrdinaryRow
  rw [taggedChunks_mutual_iff]
  constructor
  · intro h
    exact ⟨(headerChunk_comparison V _ _).mp (h 0),h 1⟩
  · rintro ⟨h,hh⟩ (n|n) 
    · exact (headerChunk_comparison V _ _).mpr h
    · cases n with
      | zero=>exact hh
      | succ n=>exact emptyChunk_mutual V

theorem transferOrdinaryRow_no_mixed (x y : RawPlacementPresentation b) (t : Rank c)
    (i : ℕ) (p : TransferAuxAt hS e hLam t × ℕ)
    (V : ∀ _q : Before t,ℕ→ℕ→Prop) :
    (¬PlacementRecord.Mutual V (transferOrdinaryRow hS e hLam D x t (.inl i))
      (transferOrdinaryRow hS e hLam D y t (.inr p))) ∧
    (¬PlacementRecord.Mutual V (transferOrdinaryRow hS e hLam D x t (.inr p))
      (transferOrdinaryRow hS e hLam D y t (.inl i))) := by
  constructor
  · intro h
    have hh := ((transferOrdinaryRow_compare hS e hLam D x y t (.inl i) (.inr p) V).mp h).1
    simp [transferOrdinaryHeader,transferAuxTag] at hh
  · intro h
    have hh := ((transferOrdinaryRow_compare hS e hLam D x y t (.inr p) (.inl i) V).mp h).1
    simp [transferOrdinaryHeader,transferAuxTag] at hh

theorem transferOrdinaryRow_auxOrigin {x y : RawPlacementPresentation b} {t : Rank c}
    {p q : TransferAuxAt hS e hLam t × ℕ}
    (V : ∀ _q : Before t,ℕ→ℕ→Prop)
    (h : PlacementRecord.Mutual V (transferOrdinaryRow hS e hLam D x t (.inr p))
      (transferOrdinaryRow hS e hLam D y t (.inr q))) :
    p.1=q.1 :=
  Subtype.ext (Subtype.ext (transferAuxTag_injective
    ((transferOrdinaryRow_compare hS e hLam D x y t (.inr p) (.inr q) V).mp h).1))

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferOrdinaryRow_auxOrigin
