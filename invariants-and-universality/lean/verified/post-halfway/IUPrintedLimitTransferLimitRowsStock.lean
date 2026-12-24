import IUPrintedLimitTransferSlotsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {lam : Rank b}
variable [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)]
variable {H : Set (RawPlacementPresentation b)}
variable (hS : TransferCofinal S lam) (e : S ≃o Rank c) (hLam : lam∈S)
variable (schema : ℕ→ℕ→Option (Before lam)) (D : ErasureReaders H S)

local notation "bt" => (e (Subtype.mk lam hLam))

abbrev TransferLimitType (t : Rank c) := ℕ ⊕ (NameFlagDescription b × Bool × TransferPackType ℕ t)

def transferSameRankWord (x : RawPlacementPresentation b) (i : ℕ) : TransferTypedWord ℕ :=
  transportTransferWord schema (transferPathRep hS e hLam) (sourceTransferWord schema x i.unpair.1)

def transferFlagComponent (x : RawPlacementPresentation b) :
    DecorationLeaf bt→PlacementReference bt ⊕ TransferTypedWord ℕ
  | .inl q=>.inl (q.1,transferPlainSlot hS e hLam q.1.1 q.2)
  | .inr i=>.inr (transferSameRankWord hS e hLam schema x i)

def transferLimitSchema : TransferLimitType (b:=b) bt→ℕ→Option (Before bt)
  | .inl n=>transportTransferSchema hS e hLam schema n
  | .inr a=>transferPackSchema (transportTransferSchema hS e hLam schema) a.2.2

def transferLimitWordFromRole (x : RawPlacementPresentation b) :
    ℕ⊕DecorationRequest (NameFlagDescription b) bt→TransferTypedWord (TransferLimitType (b:=b) bt)
  | .inl i=>let w := transferSameRankWord hS e hLam schema x i
    ⟨.inl w.type,w.slots⟩
  | .inr a=>let w := transferPackWord (a.2.map (transferFlagComponent hS e hLam schema x))
    ⟨.inr (a.1,(nameDecoration e D).sign x a.1 (a.2.map (DecorationLeaf.raw bt)),w.type),w.slots⟩

def transferLimitWord (x : RawPlacementPresentation b) (i : ℕ) :
    TransferTypedWord (TransferLimitType (b:=b) bt) :=
  match transferSlotRole hS e hLam bt i with
  | .inl j=>transferLimitWordFromRole hS e hLam schema D x (decorationRole bt j)
  | .inr (q,_)=>False.elim (transferAuxAt_not_target hS e hLam q)

def transferRaw (x : RawPlacementPresentation b) : RawPlacementPresentation c :=
  fun t i=>if ht : t=bt then
    ht.symm ▸ transferTypedRow (transferLimitSchema hS e hLam schema) (transferLimitWord hS e hLam schema D x i)
  else transferOrdinaryRow hS e hLam D x t (transferSlotRole hS e hLam t i)

theorem transferRaw_at_limit (x : RawPlacementPresentation b) (i : ℕ) :
    transferRaw hS e hLam schema D x bt i=
      transferTypedRow (transferLimitSchema hS e hLam schema) (transferLimitWord hS e hLam schema D x i) := by
  simp [transferRaw]

theorem transferRaw_ordinary (x : RawPlacementPresentation b) {t : Rank c} (ht : t≠bt) (i : ℕ) :
    transferRaw hS e hLam schema D x t i=
      transferOrdinaryRow hS e hLam D x t (transferSlotRole hS e hLam t i) := by
  simp [transferRaw,ht]

theorem transferLimitWord_oldSlot (x : RawPlacementPresentation b) (i : ℕ) :
    transferLimitWord hS e hLam schema D x (transferOldSlot hS e hLam bt i)=
    transferLimitWordFromRole hS e hLam schema D x (decorationRole bt i) := by
  rw [transferLimitWord,transferOldSlot,transferSlotRole_raw]

omit [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferLimitComponent_compare (x y : RawPlacementPresentation b)
    (X Y : RawPlacementPresentation c)
    (hEarly : ∀ (q : Before bt) i j,
      placementLetterEq X Y q.1 (transferPlainSlot hS e hLam q.1 i) (transferPlainSlot hS e hLam q.1 j) ↔
      placementLetterEq (compressedRaw e D x) (compressedRaw e D y) q.1 i j)
    (hSame : ∀ i j,
      ((transferSameRankWord hS e hLam schema x i).type=(transferSameRankWord hS e hLam schema y j).type ∧
        ∀ n,PlacementTermMatch X Y
          (transferTypedTerm (transportTransferSchema hS e hLam schema) (transferSameRankWord hS e hLam schema x i) n)
          (transferTypedTerm (transportTransferSchema hS e hLam schema) (transferSameRankWord hS e hLam schema y j) n)) ↔
      placementLetterEq (compressedRaw e D x) (compressedRaw e D y) bt i j)
    (p q : DecorationLeaf bt) :
    transferComponentMatch (transportTransferSchema hS e hLam schema) X Y
      (transferFlagComponent hS e hLam schema x p) (transferFlagComponent hS e hLam schema y q) ↔
    decorationLeafEq (nameDecoration e D) x y bt p q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      change (p.1=q.1 ∧ _) ↔ (some p.1=some q.1 ∧ _)
      rw [Option.some.injEq]
      refine and_congr_right fun h=>?_
      rcases p with ⟨p,i⟩
      rcases q with ⟨q,j⟩
      change p=q at h
      subst q
      exact hEarly p i j
    | inr j=>simp [transferFlagComponent, transferComponentMatch,decorationLeafEq,DecorationLeaf.layout]
  | inr i =>
    cases q with
    | inl q=>simp [transferFlagComponent, transferComponentMatch,decorationLeafEq,DecorationLeaf.layout]
    | inr j=>exact (hSame i j).trans (and_iff_right_of_imp (fun _=>rfl)).symm

omit [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem transferLimitRole_compare (x y : RawPlacementPresentation b)
    (X Y : RawPlacementPresentation c)
    (hEarly : ∀ (q : Before bt) i j,
      placementLetterEq X Y q.1 (transferPlainSlot hS e hLam q.1 i) (transferPlainSlot hS e hLam q.1 j) ↔
      placementLetterEq (compressedRaw e D x) (compressedRaw e D y) q.1 i j)
    (hSame : ∀ i j,
      ((transferSameRankWord hS e hLam schema x i).type=(transferSameRankWord hS e hLam schema y j).type ∧
        ∀ n,PlacementTermMatch X Y
          (transferTypedTerm (transportTransferSchema hS e hLam schema) (transferSameRankWord hS e hLam schema x i) n)
          (transferTypedTerm (transportTransferSchema hS e hLam schema) (transferSameRankWord hS e hLam schema y j) n)) ↔
      placementLetterEq (compressedRaw e D x) (compressedRaw e D y) bt i j)
    (p q : ℕ⊕DecorationRequest (NameFlagDescription b) bt) :
    let w := transferLimitWordFromRole hS e hLam schema D x p
    let z := transferLimitWordFromRole hS e hLam schema D y q
    (w.type=z.type ∧ ∀ n,PlacementTermMatch X Y
      (transferTypedTerm (transferLimitSchema hS e hLam schema) w n)
      (transferTypedTerm (transferLimitSchema hS e hLam schema) z n)) ↔
      decorationRoleEq (nameDecoration e D) x y bt p q := by
  rcases p with i|⟨a,L⟩ <;> rcases q with j|⟨d,M⟩
  · simpa only [transferLimitWordFromRole,transferTypedTerm,transferLimitSchema,decorationRoleEq,Sum.inl.injEq,nameDecoration]
      using hSame i j
  · simp [transferLimitWordFromRole,decorationRoleEq]
  · simp [transferLimitWordFromRole,decorationRoleEq]
  · simp only [transferLimitWordFromRole,Sum.inr.injEq,Prod.mk.injEq,decorationRoleEq]
    have hTerms := transferPackWord_compare (transportTransferSchema hS e hLam schema) X Y
      (L.map (transferFlagComponent hS e hLam schema x)) (M.map (transferFlagComponent hS e hLam schema y))
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at hTerms
    have hList :
        List.Forall₂ (fun p q=>transferComponentMatch (transportTransferSchema hS e hLam schema) X Y
          (transferFlagComponent hS e hLam schema x p) (transferFlagComponent hS e hLam schema y q)) L M ↔
        List.Forall₂ (decorationLeafEq (nameDecoration e D) x y bt) L M :=
      ⟨fun h=>h.imp fun p q h=> (transferLimitComponent_compare hS e hLam schema D x y X Y hEarly hSame p q).mp h,
       fun h=>h.imp fun p q h=> (transferLimitComponent_compare hS e hLam schema D x y X Y hEarly hSame p q).mpr h⟩
    have he :
        (∀ n, PlacementTermMatch X Y
          (transferTypedTerm (transferLimitSchema hS e hLam schema)
            ⟨.inr (a,(nameDecoration e D).sign x a (L.map (DecorationLeaf.raw bt)),
                (transferPackWord (L.map (transferFlagComponent hS e hLam schema x))).type),
              (transferPackWord (L.map (transferFlagComponent hS e hLam schema x))).slots⟩ n)
          (transferTypedTerm (transferLimitSchema hS e hLam schema)
            ⟨.inr (d,(nameDecoration e D).sign y d (M.map (DecorationLeaf.raw bt)),
                (transferPackWord (M.map (transferFlagComponent hS e hLam schema y))).type),
              (transferPackWord (M.map (transferFlagComponent hS e hLam schema y))).slots⟩ n)) ↔
        (∀ n, PlacementTermMatch X Y
          (transferTypedTerm (transferPackSchema (transportTransferSchema hS e hLam schema))
            (transferPackWord (L.map (transferFlagComponent hS e hLam schema x))) n)
          (transferTypedTerm (transferPackSchema (transportTransferSchema hS e hLam schema))
            (transferPackWord (M.map (transferFlagComponent hS e hLam schema y))) n)) := Iff.rfl
    rw [he,←hList,←hTerms]
    tauto

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferLimitRole_compare
