import IUPrintedLimitTransferLimitRowsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 8200000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {lam : Rank b}
variable [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)]
variable {H : Set (RawPlacementPresentation b)}
variable (hS : TransferCofinal S lam) (e : S ≃o Rank c) (hLam : lam∈S)
variable (schema : ℕ→ℕ→Option (Before lam)) (D : ErasureReaders H S)

local notation "bt" => (e (Subtype.mk lam hLam))
local notation "orig" => (decoratedRaw (nameDecoration e D))
local notation "newRaw" => (transferRaw hS e hLam schema D)

omit [Countable (Rank b)] [Nonempty (NameFlagDescription b)] in
theorem repeated_slotPair_compare (x y : RawPlacementPresentation b) (q : Rank b) (i j : ℕ) :
    placementLetterEq (repeatedRaw x) (repeatedRaw y) q (Nat.pair i 0) (Nat.pair j 0) ↔
      placementLetterEq x y q i j := by
  have hi := repeatedRaw_slotOriginal x q (Nat.pair i 0)
  have hj := repeatedRaw_slotOriginal y q (Nat.pair j 0)
  simp only [Nat.unpair_pair] at hi hj
  exact ⟨fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_trans _ _ _ _ _ _ _
    (letterEq_flip _ _ _ _ _ hi) h) hj,
    fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_trans _ _ _ _ _ _ _ hi h)
      (letterEq_flip _ _ _ _ _ hj)⟩

def TransferLocalComparison (x y : RawPlacementPresentation b) (t : Rank c) : Prop :=
  (∀ i j, placementLetterEq (newRaw x) (newRaw y) t
      (transferOldSlot hS e hLam t i) (transferOldSlot hS e hLam t j) ↔
    placementLetterEq (orig x) (orig y) t i j) ∧
  (∀ (q : TransferAuxAt hS e hLam t) i j,placementLetterEq (newRaw x) (newRaw y) t
      (transferRawSlot hS e hLam t (.inr (q,i))) (transferRawSlot hS e hLam t (.inr (q,j))) ↔
    placementLetterEq (repeatedRaw x) (repeatedRaw y) q.1.1 i j)

theorem transferRaw_localComparison (hMode : SourceUsesTypedPaths schema H)
    {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H) :
    ∀ t : Rank c, HasSameRosterBelow x y (e.symm t).1 →
      TransferLocalComparison hS e hLam schema D x y t := by
  intro t
  induction t using (placementRankWF c).induction with
  | h t ih =>
    intro hPre
    have down (q : Before t) : HasSameRosterBelow x y (e.symm q.1).1 :=
      hPre.down (e.symm.monotone q.2.le)
    have hPlain (q : Before t) (i j : ℕ) :
        placementLetterEq (newRaw x) (newRaw y) q.1
          (transferPlainSlot hS e hLam q.1 i) (transferPlainSlot hS e hLam q.1 j) ↔
          placementLetterEq (compressedRaw e D x) (compressedRaw e D y) q.1 i j :=
      ((ih q.1 q.2 (down q)).1 (plainSlot i) (plainSlot j)).trans
        (decoratedPlainEq (nameDecoration e D) x y q.1 i j)
    by_cases ht : t=bt
    · subst t
      have hRep (q : Before lam) (i j : ℕ) :
          placementLetterEq (newRaw x) (newRaw y) (transferLocation hS e hLam q).1
            (transferPathRep hS e hLam q i) (transferPathRep hS e hLam q j) ↔
          placementLetterEq x y q.1 i j := by
        let t := transferLocation hS e hLam q
        by_cases hq : q.1∈S
        · simp only [transferPathRep,dite_eq_left hq]
          refine (hPlain t _ _).trans ?_
          have hT := compressedLetterEq_iff e D t.1 x hx y hy (down t) (Nat.pair i 0) (Nat.pair j 0)
          have hQ : (e.symm t.1).1=q.1 := by simp only [t,transferLocation_kept hS e hLam q hq,e.symm_apply_apply]
          rw [hQ] at hT
          exact hT.trans (repeated_slotPair_compare x y q.1 i j)
        · simp only [transferPathRep,dite_eq_right hq]
          exact ((ih t.1 t.2 (down t)).2 ⟨q,hq,rfl⟩ _ _).trans (repeated_slotPair_compare x y q.1 i j)
      have hAt (i j : ℕ) : placementLetterEq (repeatedRaw x) (repeatedRaw y) lam i j ↔
          placementLetterEq (compressedRaw e D x) (compressedRaw e D y) bt i j := by
        simpa only [e.symm_apply_apply] using (compressedLetterEq_iff e D bt x hx y hy hPre i j).symm
      have hSame (i j : ℕ) :=
        (transportTransfer_actualPlain_compare hS e hLam schema (transferPathRep hS e hLam)
          hMode hx hy (newRaw x) (newRaw y) hRep i j).trans (hAt i j)
      constructor
      · intro i j
        rw [placementLetterEq_unfold,transferRaw_at_limit,transferRaw_at_limit,
          transferLimitWord_oldSlot,transferLimitWord_oldSlot,transferTypedRow_compare,
          decoratedLetterEq_roles]
        exact transferLimitRole_compare hS e hLam schema D x y (newRaw x) (newRaw y) hPlain hSame
          (decorationRole bt i) (decorationRole bt j)
      · exact fun q=>False.elim (transferAuxAt_not_target hS e hLam q)
    · constructor
      · intro i j
        rw [placementLetterEq_unfold,transferRaw_ordinary hS e hLam schema D x ht,
          transferRaw_ordinary hS e hLam schema D y ht,transferOldSlot,transferOldSlot,
          transferSlotRole_raw,transferSlotRole_raw,transferOrdinaryRow_compare]
        simp only [transferOrdinaryHeader,true_and,transferOrdinaryCore,redirectChunk_mutual_iff]
        rw [placementLetterEq_unfold]
        apply mutual_congr_previous
        exact fun q i j=>(ih q.1 q.2 (down q)).1 i j
      · intro q i j
        rw [placementLetterEq_unfold,transferRaw_ordinary hS e hLam schema D x ht,
          transferRaw_ordinary hS e hLam schema D y ht,transferSlotRole_raw,transferSlotRole_raw,
          transferOrdinaryRow_compare]
        simp only [transferOrdinaryHeader,true_and,transferOrdinaryCore,redirectChunk_mutual_iff]
        refine auxiliaryNameRow_match D q.2.1 e t hx (transferAuxAt_before hS e hLam q).le
          (hPre.down (transferAuxAt_before hS e hLam q).le) _ ?_ i j
        intro p hp i' j'
        exact (hPlain ⟨e p,hp⟩ i' j').trans (by
          have h0 := compressedLetterEq_iff e D (e p) x hx y hy (down ⟨e p,hp⟩) i' j'
          simpa only [e.symm_apply_apply] using h0)

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferRaw_localComparison
