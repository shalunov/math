import IUPrintedLimitTransferLimitRowsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {lam : Rank b}
variable [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)]
variable {H : Set (RawPlacementPresentation b)}
variable (hS : TransferCofinal S lam) (e : S ≃o Rank c) (hLam : lam∈S)
variable (schema : ℕ→ℕ→Option (Before lam)) (D : ErasureReaders H S)

local notation "bt" => (e (Subtype.mk lam hLam))
local notation "moveSchema" => (transportTransferSchema hS e hLam schema)

local instance transferTypeMeasurable (t : Rank c) : MeasurableSpace (TransferLimitType (b:=b) t) := ⊤
local instance transferTypeSingletons (t : Rank c) :
    MeasurableSingletonClass (TransferLimitType (b:=b) t) := ⟨fun _=>trivial⟩
local instance transferLayoutMeasurable (t : Rank c) : MeasurableSpace (Before t ⊕ ℕ) := ⊤
local instance transferLayoutSingletons (t : Rank c) : MeasurableSingletonClass (Before t ⊕ ℕ) :=
  ⟨fun _=>trivial⟩
local instance transferListMeasurable (t : Rank c) : MeasurableSpace (TransferPackType ℕ t) := ⊤
local instance transferListSingletons (t : Rank c) : MeasurableSingletonClass (TransferPackType ℕ t) :=
  ⟨fun _=>trivial⟩

omit [Nonempty (NameFlagDescription b)] in
theorem transferPackedLayout_measurable (L : List (DecorationLeaf bt)) :
    Measurable (fun x : RawPlacementPresentation b=>(transferPackWord
      (L.map (transferFlagComponent hS e hLam schema x))).type) := by
  induction L with
  | nil=>exact measurable_const
  | cons a L ih =>
    have head : Measurable (fun x : RawPlacementPresentation b=>
        (Sum.map Prod.fst TransferTypedWord.type (transferFlagComponent hS e hLam schema x a))) := by
      cases a with
      | inl _=>exact measurable_const
      | inr i=>exact (measurable_from_nat (f:=Sum.inr)).comp (sourceTransferHeader_measurable (lam:=lam) i.unpair.1)
    exact (measurable_of_countable (fun s : (Before bt ⊕ ℕ)×TransferPackType ℕ bt=>s.1::s.2)).comp
      (head.prodMk ih)

omit [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferPackedSlots_measurable (L : List (DecorationLeaf bt)) (n : ℕ) :
    Measurable (fun x : RawPlacementPresentation b=>(transferPackWord
      (L.map (transferFlagComponent hS e hLam schema x))).slots n) := by
  simp only [transferPackWord,transferPackSlots,List.getElem?_map]
  cases h : L[n.unpair.1]? with
  | none=>exact measurable_const
  | some a=>cases a with
    | inl _=>exact measurable_const
    | inr i =>
      exact transportTransferWord_sourceSlot_measurable schema (transferPathRep hS e hLam) i.unpair.1 n.unpair.2

theorem transferLimitWord_measurable_type (i : ℕ) :
    Measurable (fun x : RawPlacementPresentation b=>(transferLimitWord hS e hLam schema D x i).type) := by
  unfold transferLimitWord
  cases transferSlotRole hS e hLam bt i with
  | inr a=>exact False.elim (transferAuxAt_not_target hS e hLam a.1)
  | inl k=>
    cases h : @decorationRole c (NameFlagDescription b) _ _ _ bt k with
    | inl j=>
      simp only [h,transferLimitWordFromRole]
      exact (measurable_from_nat (f:=Sum.inl)).comp
        (sourceTransferHeader_measurable (lam:=lam) j.unpair.1)
    | inr a=>
      simp only [h,transferLimitWordFromRole]
      let f : Bool×TransferPackType ℕ bt→TransferLimitType (b:=b) bt :=
        fun s=>.inr (a.1,s.1,s.2)
      exact (measurable_of_countable f).comp
        ((nameDecoration_sign_measurable e D a.1 (a.2.map (DecorationLeaf.raw bt))).prodMk
          (transferPackedLayout_measurable hS e hLam schema a.2))

theorem transferLimitWord_measurable_slots (i n : ℕ) :
    Measurable (fun x : RawPlacementPresentation b=>(transferLimitWord hS e hLam schema D x i).slots n) := by
  unfold transferLimitWord
  cases transferSlotRole hS e hLam bt i with
  | inr a=>exact False.elim (transferAuxAt_not_target hS e hLam a.1)
  | inl k=>
    cases h : @decorationRole c (NameFlagDescription b) _ _ _ bt k with
    | inl j=>
      simp only [h,transferLimitWordFromRole]
      exact transportTransferWord_sourceSlot_measurable schema (transferPathRep hS e hLam) j.unpair.1 n
    | inr a=>
      simp only [h,transferLimitWordFromRole]
      exact transferPackedSlots_measurable hS e hLam schema a.2 n

omit [Nonempty (NameFlagDescription b)] [Countable (Rank b)] in
theorem transferRedirect_measurable (t : Rank c) (f : Rank c→ℕ→ℕ)
    (A : RawPlacementPresentation b→DecorationRow t)
    (hA : ∀ P,Measurable (fun x=>A x P)) (Q : PlacementRecord t) :
    Measurable (fun x=>redirectChunk f (A x) Q) := by
  apply measurable_decide_row
  refine measurableSet_exists_countable_readout _ fun P=>?_
  exact measurableSet_readout_and_constant (fun x=>A x P=true) (rewriteRecord f P=Q)
    (measurableSet_eq_fun (hA P) measurable_const)

theorem transferOrdinaryRow_measurable (t : Rank c) (a : TransferSlotRole hS e hLam t)
    (P : PlacementRecord t) : Measurable (fun x=>transferOrdinaryRow hS e hLam D x t a P) := by
  let n := P.1.unpair.1
  let Q : PlacementRecord t := (P.1.unpair.2,P.2)
  have hP : (Nat.pair n Q.1,Q.2)=P := Prod.ext (Nat.pair_unpair _) rfl
  rw [← hP]
  simp only [transferOrdinaryRow,taggedChunks_read]
  cases n with
  | zero=>exact measurable_const
  | succ j=>
    cases j with
    | succ j=>exact measurable_const
    | zero=>
      cases a with
      | inl i=>apply transferRedirect_measurable
               intro T
               exact measurable_pi_iff.mp (measurable_pi_iff.mp (measurable_pi_iff.mp
                 (nameDecoration_measurable e D) t) i) T
      | inr p=>exact transferRedirect_measurable t _ _ (auxiliaryNameRow_measurable D p.1.2.1 e t p.2) Q

theorem transferRaw_measurable : Measurable (transferRaw hS e hLam schema D) := by
  refine Measurable.of_eval fun t=>Measurable.of_eval fun i=>Measurable.of_eval fun Q=>?_
  by_cases ht : t=bt
  · subst t
    simp only [transferRaw_at_limit]
    exact transferTypedRow_measurable (transferLimitSchema hS e hLam schema)
      (fun x=>transferLimitWord hS e hLam schema D x i)
      (transferLimitWord_measurable_type hS e hLam schema D i)
      (transferLimitWord_measurable_slots hS e hLam schema D i) Q
  · simp only [transferRaw_ordinary hS e hLam schema D _ ht]
    exact transferOrdinaryRow_measurable hS e hLam D t _ Q

theorem transferRaw_typed (x : RawPlacementPresentation b) (i : ℕ) :
    ∃ w : TransferTypedWord ℕ, ∀ P,transferRaw hS e hLam schema D x bt i P=true ↔
      PlacementWord.asRecords (r:=bt) (w.type,
        transferTypedTerm (transferEncodedSchema (transferLimitSchema hS e hLam schema)) w) P := by
  let v := transferLimitWord hS e hLam schema D x i
  refine ⟨⟨transferTypeCode v.type,v.slots⟩,fun P=>?_⟩
  rw [transferRaw_at_limit]
  simp only [transferTypedRow,decide_eq_true_eq]
  have hv : transferTypedTerm (transferEncodedSchema (transferLimitSchema hS e hLam schema))
      ⟨transferTypeCode v.type,v.slots⟩ = transferTypedTerm (transferLimitSchema hS e hLam schema) v := by
    funext n
    unfold transferTypedTerm
    rw [show (⟨transferTypeCode v.type,v.slots⟩ : TransferTypedWord ℕ).type=transferTypeCode v.type from rfl,
      transferEncodedSchema_at]
  rw [hv]
  rfl

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferRaw_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferRaw_typed
