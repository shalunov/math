import IUPrintedErasureExpansionSyntaxStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : Ordinal.{u}} {r : Rank b}
variable {H : Set (RawPlacementPresentation b)} {S : Set (Rank b)}

theorem repeatedRaw_slotOriginal (x : RawPlacementPresentation b) (r : Rank b) (i : ℕ) :
    placementLetterEq (repeatedRaw x) x r i i.unpair.1 :=
  (letterEq_rewrite_left _ (fun _=>dropRepeat_surj) _ _ _ _ _).mpr (letterEq_refl x r _)

theorem repeatedRaw_sameRoster (x : RawPlacementPresentation b) (r : Rank b) :
    PlacementRosterLe (repeatedRaw x) x r ∧ PlacementRosterLe x (repeatedRaw x) r := by
  refine ⟨fun i=>⟨i.unpair.1,repeatedRaw_slotOriginal x r i⟩,?_⟩
  intro i
  obtain ⟨j,hj⟩ := dropRepeat_surj i
  exact ⟨j,by
    change j.unpair.1=i at hj
    simpa only [hj] using letterEq_flip _ _ _ _ _ (repeatedRaw_slotOriginal x r j)⟩

theorem expansionForest_exists (D : ErasureReaders H S) (x : RawPlacementPresentation b)
    (l : List (RawSlot b)) (h : ∀ p∈l,∃ T,expansionValid D x T (.one p)) :
    ∃ T,expansionValid D x T (.many l) := by
  induction l with
  | nil => exact ⟨.nil,rfl⟩
  | cons p l ih =>
    obtain ⟨T,hT⟩ := h p (List.mem_cons_self)
    obtain ⟨U,hU⟩ := ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))
    exact ⟨.cons T U,hT,hU⟩

theorem expansionTerm_exists [Countable (Rank b)] (D : ErasureReaders H S)
    {x : RawPlacementPresentation b} (hx : x∈H) (r : Rank b) :
    ∀ i : ℕ,∃ T,expansionValid D x T (.one (r,i)) := by
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i
    by_cases hS : r∈S
    · exact ⟨.keep r i,rfl,hS⟩
    · obtain ⟨n,C,hC⟩ := nameExists (D r hS) hx i i.unpair.1
        (fun q=>repeatedRaw_sameRoster x q.1) (repeatedRaw_slotOriginal x r i)
      obtain ⟨U,hU⟩ := expansionForest_exists D x (sourceSlots C)
        (fun p hp=>ih p.1 (sourceSlots_below C p hp) p.2)
      exact ⟨.erased r n (targetSlots C) U,rfl,hS,C,rfl,hC,hU⟩

def expansionSlotMatch (x y : RawPlacementPresentation b) (p t : RawSlot b) : Prop :=
  p.1=t.1 ∧ placementLetterEq (repeatedRaw x) (repeatedRaw y) p.1 p.2 t.2

def expansionTaskMatch (x y : RawPlacementPresentation b) :
    ExpansionTask b→ExpansionTask b→Prop
  | .one p,.one t=>expansionSlotMatch x y p t
  | .many v,.many w=>List.Forall₂ (expansionSlotMatch x y) v w
  | _,_=>False

theorem slotRequestMatch_source_target {x y : RawPlacementPresentation b} {C D : SlotRequirements r}
    (h : List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C D) :
    targetSlots C=targetSlots D ∧ List.Forall₂ (expansionSlotMatch x y) (sourceSlots C) (sourceSlots D) := by
  induction h with
  | nil => exact ⟨rfl,List.Forall₂.nil⟩
  | cons hp _ ih =>
    exact ⟨List.cons.injEq _ _ _ _ |>.mpr ⟨Prod.ext (congrArg Subtype.val hp.1) hp.2.1,ih.1⟩,
      List.Forall₂.cons ⟨congrArg Subtype.val hp.1,hp.2.2⟩ ih.2⟩

theorem source_target_slotRequestMatch {x y : RawPlacementPresentation b} {C D : SlotRequirements r}
    (hT : targetSlots C=targetSlots D)
    (hS : List.Forall₂ (expansionSlotMatch x y) (sourceSlots C) (sourceSlots D)) :
    List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C D := by
  induction C generalizing D with
  | nil =>
    cases D with
    | nil => exact List.Forall₂.nil
    | cons t D => simp [targetSlots] at hT
  | cons p C ih =>
    cases D with
    | nil => simp [targetSlots] at hT
    | cons t D =>
      have hT' := List.cons.inj hT
      have hS' := List.forall₂_cons.mp hS
      exact List.Forall₂.cons
        ⟨Subtype.ext (congrArg (fun p : RawSlot b=>p.1) hT'.1), (Prod.mk.inj hT'.1).2,hS'.1.2⟩
        (ih hT'.2 hS'.2)

theorem append_forall₂_split {α : Type v} {E : α→α→Prop} {p q s t : List α}
    (he : p.length=s.length) (h : List.Forall₂ E (p++q) (s++t)) :
    List.Forall₂ E p s ∧ List.Forall₂ E q t := by
  induction p generalizing s with
  | nil =>
    have hs := List.length_eq_zero_iff.mp he.symm
    subst s
    exact ⟨List.Forall₂.nil,h⟩
  | cons a p ih =>
    cases s with
    | nil => simp at he
    | cons b s =>
      obtain ⟨e,hh⟩ := List.forall₂_cons.mp h
      have H := ih (Nat.succ.inj he) hh
      exact ⟨List.Forall₂.cons e H.1,H.2⟩

theorem shape_eq_leafCount {T U : ErasureTree (Rank b)} (e : T.shape=U.shape) :
    T.leaves.length=U.leaves.length := by
  rw [← T.shape_leafCount,← U.shape_leafCount,e]

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expansionTerm_exists
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.source_target_slotRequestMatch
