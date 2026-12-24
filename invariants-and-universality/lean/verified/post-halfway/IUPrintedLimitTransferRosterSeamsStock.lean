import IUPrintedLimitTransferLocalComparisonStock
import IUPrintedLimitTransferOuterBoundaryStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 6400000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {lam : Rank b}
variable [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)]
variable {H : Set (RawPlacementPresentation b)}
variable (hS : TransferCofinal S lam) (e : S ≃o Rank c) (hLam : lam∈S)
variable (schema : ℕ→ℕ→Option (Before lam)) (D : ErasureReaders H S)

local notation "bt" => (e (Subtype.mk lam hLam))
local notation "orig" => (decoratedRaw (nameDecoration e D))
local notation "newRaw" => (transferRaw hS e hLam schema D)
local notation "role" => (transferSlotRole hS e hLam)
local notation "slot" => (transferRawSlot hS e hLam)
local notation "old" => (transferOldSlot hS e hLam)

theorem transferRaw_read_sameRole (x : RawPlacementPresentation b) (t : Rank c) {i j : ℕ}
    (h : role t i=role t j) : newRaw x t i=newRaw x t j := by
  by_cases ht : t=bt
  · subst t
    rw [transferRaw_at_limit,transferRaw_at_limit]
    unfold transferLimitWord
    rw [h]
  · rw [transferRaw_ordinary hS e hLam schema D x ht,
      transferRaw_ordinary hS e hLam schema D x ht,h]

theorem transferRaw_substitute_role (x y : RawPlacementPresentation b) (t : Rank c) {i j : ℕ}
    (p q : TransferSlotRole hS e hLam t)
    (hi : role t i=p) (hj : role t j=q) :
    placementLetterEq (newRaw x) (newRaw y) t i j ↔
      placementLetterEq (newRaw x) (newRaw y) t (slot t p) (slot t q) := by
  rw [placementLetterEq_unfold,placementLetterEq_unfold,
    transferRaw_read_sameRole hS e hLam schema D x t (hi.trans (transferSlotRole_raw hS e hLam t p).symm),
    transferRaw_read_sameRole hS e hLam schema D y t (hj.trans (transferSlotRole_raw hS e hLam t q).symm)]

theorem transferRaw_no_mixed (x y : RawPlacementPresentation b) (t : Rank c)
    (i : ℕ) (p : TransferAuxAt hS e hLam t × ℕ) :
    (¬placementLetterEq (newRaw x) (newRaw y) t (old t i) (slot t (.inr p))) ∧
    (¬placementLetterEq (newRaw x) (newRaw y) t (slot t (.inr p)) (old t i)) := by
  by_cases ht : t=bt
  · subst t
    exact False.elim (transferAuxAt_not_target hS e hLam p.1)
  · simp only [placementLetterEq_unfold,transferRaw_ordinary hS e hLam schema D x ht,
      transferRaw_ordinary hS e hLam schema D y ht,transferOldSlot,transferSlotRole_raw]
    exact transferOrdinaryRow_no_mixed hS e hLam D x y t i p _

theorem transferRaw_emptyFlag_no_le (hLim : IsSuccLimit lam.1)
    (x y : RawPlacementPresentation b) (t : Rank c) (a : NameFlagDescription b) (ht : t.1=0)
    (hSgn : (nameDecoration e D).sign x a []≠(nameDecoration e D).sign y a []) :
    ¬ PlacementRosterLe (newRaw x) (newRaw y) t := by
  intro hh
  have away : t≠bt := by
    intro h
    exact (Ordinal.isSuccLimit_iff.mp (transferTarget_isSuccLimit hS e hLam hLim)).1
      ((congrArg Subtype.val h).symm.trans ht)
  obtain ⟨i,hi⟩ := decorationRole_flag t (a,[])
  obtain ⟨j,hj⟩ := hh (old t i)
  cases hJ : role t j with
  | inl k=>
    have he := (transferRaw_substitute_role hS e hLam schema D x y t (.inl i) (.inl k)
      (transferSlotRole_raw hS e hLam t _) hJ).mp hj
    simp only [placementLetterEq_unfold,transferRaw_ordinary hS e hLam schema D x away,
      transferRaw_ordinary hS e hLam schema D y away,transferSlotRole_raw,
      transferOrdinaryRow_compare,transferOrdinaryHeader,true_and,transferOrdinaryCore,
      redirectChunk_mutual_iff,decoratedRaw,taggedChunks_mutual_iff,hi] at he
    have h0 := he 0
    cases hk : @decorationRole c (NameFlagDescription b) _ _ _ t k with
    | inl k' =>
      simp only [hk,roleChunks,List.map_nil] at h0
      have hf := (headerChunk_comparison _ _ _).mp h0
      exact (Nat.ne_of_gt (flagHeader_pos a [] _)) hf
    | inr p =>
      obtain ⟨d,L⟩ := p
      simp only [hk,roleChunks,List.map_nil] at h0
      obtain ⟨rfl,hL,hSign⟩ := (flagHeader_eq_iff _ _ _ _ _ _).mp
        ((headerChunk_comparison _ _ _).mp h0)
      have hnil : L=[] := List.map_eq_nil_iff.mp hL.symm
      subst L
      exact hSgn hSign
  | inr p=>
    exact (transferRaw_no_mixed hS e hLam schema D x y t i p).1
      ((transferRaw_substitute_role hS e hLam schema D x y t (.inl i) (.inr p)
        (transferSlotRole_raw hS e hLam t _) hJ).mp hj)

theorem transferRaw_rosterSeams (hLim : IsSuccLimit lam.1) (hMode : SourceUsesTypedPaths schema H) :
    TransferRosterSeams e D newRaw := by
  constructor
  · intro x hx y hy t hPre hLe i
    have cmp := (transferRaw_localComparison hS e hLam schema D hMode hx hy t hPre).1
    obtain ⟨j,hj⟩ := hLe (old t i)
    cases hJ : role t j with
    | inl k =>
      exact ⟨k,(cmp i k).mp ((transferRaw_substitute_role hS e hLam schema D x y t
        (.inl i) (.inl k) (transferSlotRole_raw hS e hLam t _) hJ).mp hj)⟩
    | inr p =>
      exact False.elim ((transferRaw_no_mixed hS e hLam schema D x y t i p).1
        ((transferRaw_substitute_role hS e hLam schema D x y t (.inl i) (.inr p)
          (transferSlotRole_raw hS e hLam t _) hJ).mp hj))
  · intro x hx y hy t hPre hBefore hLe i
    have cmp := transferRaw_localComparison hS e hLam schema D hMode hx hy t hPre
    cases hi : role t i with
    | inl k =>
      obtain ⟨j,hj⟩ := hLe k
      exact ⟨old t j,(transferRaw_substitute_role hS e hLam schema D x y t (.inl k) (.inl j)
        hi (transferSlotRole_raw hS e hLam t _)).mpr ((cmp.1 k j).mpr hj)⟩
    | inr p =>
      obtain ⟨q,k⟩ := p
      obtain ⟨j,hj⟩ := (repeated_rosterLe x y q.1.1).mpr
        (hBefore q.1.1 (transferAuxAt_before hS e hLam q).le) k
      exact ⟨slot t (.inr (q,j)),(transferRaw_substitute_role hS e hLam schema D x y t (.inr (q,k))
        (.inr (q,j)) hi (transferSlotRole_raw hS e hLam t _)).mpr ((cmp.2 q k j).mpr hj)⟩
  · intro x _ y _ t a ht hN
    exact ⟨transferRaw_emptyFlag_no_le hS e hLam schema D hLim x y t a ht hN,
      transferRaw_emptyFlag_no_le hS e hLam schema D hLim y x t a ht hN.symm⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferRaw_rosterSeams
