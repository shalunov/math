import IUPrintedTheorem458Stock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)} {r : Rank b}
variable [Countable (Rank b)] {H : Set (RawPlacementPresentation b)}
variable (D : ErasureReaders H S) (hr : r∉S)

def AuxiliaryNameWitness (x : RawPlacementPresentation b) (i n : ℕ)
    (C : SlotRequirements r) (T : ErasureTree (Rank b)) : Prop :=
  nameWorks (D r hr) (repeatedRaw x) i n C ∧ expansionValid D x T (.many (sourceSlots C))

theorem auxiliaryNameWitness_measurable (i n : ℕ) (C : SlotRequirements r)
    (T : ErasureTree (Rank b)) :
    MeasurableSet {x | AuxiliaryNameWitness D hr x i n C T} :=
  ((nameWorks_measurable (D r hr) i n C).preimage repeatedRaw_measurable).inter
    (expansionValid_measurable D T _)

theorem auxiliaryNameWitness_exists {x : RawPlacementPresentation b} (hx : x∈H) (i : ℕ) :
    ∃ n C T,AuxiliaryNameWitness D hr x i n C T := by
  obtain ⟨n,C,hC⟩ := nameExists (D r hr) hx i i.unpair.1 (repeatedRaw_sameRoster x ·.1)
    (repeatedRaw_slotOriginal x r i)
  obtain ⟨T,hT⟩ := expansionForest_exists D x (sourceSlots C) (fun p _=>
    expansionTerm_exists D hx p.1 p.2)
  exact ⟨n,C,T,hC,hT⟩

theorem auxiliaryNameWitness_transport {x y : RawPlacementPresentation b} (hPre : HasSameRosterBelow x y r)
    {i j n : ℕ} (he : placementLetterEq (repeatedRaw x) (repeatedRaw y) r i j)
    {C : SlotRequirements r} {T : ErasureTree (Rank b)} (h : AuxiliaryNameWitness D hr x i n C T) :
    ∃ C' U,AuxiliaryNameWitness D hr y j n C' U ∧ targetSlots C=targetSlots C' ∧ T.shape=U.shape ∧
      List.Forall₂ (expansionSlotMatch x y) T.leaves U.leaves := by
  obtain ⟨C',hC',hCM⟩ := repeated_name_transport hPre (D r hr) i j n C he h.1
  obtain ⟨hCT,hCP⟩ := slotRequestMatch_source_target hCM
  obtain ⟨U,hU,hShape,hLeaf⟩ := expansion_transfer D r hPre T
    (.many (sourceSlots C)) (.many (sourceSlots C')) (sourceSlots_below C) hCP h.2
  exact ⟨C',U,⟨hC',hU⟩,hCT,hShape,hLeaf⟩

theorem auxiliaryNameWitness_detect {x y : RawPlacementPresentation b} (hPre : HasSameRosterBelow x y r)
    {i j n : ℕ} {C C' : SlotRequirements r} {T U : ErasureTree (Rank b)}
    (h : AuxiliaryNameWitness D hr x i n C T) (h' : AuxiliaryNameWitness D hr y j n C' U)
    (hCT : targetSlots C=targetSlots C') (hShape : T.shape=U.shape)
    (hLeaf : List.Forall₂ (expansionSlotMatch x y) T.leaves U.leaves) :
    placementLetterEq (repeatedRaw x) (repeatedRaw y) r i j := by
  have hp := expansion_detect D r hPre T U (.many (sourceSlots C)) (.many (sourceSlots C'))
    (sourceSlots_below C) h.2 h'.2 hShape hLeaf
  exact repeated_names_separate hPre (D r hr) i j n h.1 h'.1 (source_target_slotRequestMatch hCT hp)

variable (e : S ≃o Rank c) (t : Rank c)

def auxDestCode : List (RawSlot b) → ℕ :=
  (Countable.exists_injective_nat (List (RawSlot b))).choose

theorem auxDestCode_injective : Injective (auxDestCode (b:=b)) :=
  (Countable.exists_injective_nat (List (RawSlot b))).choose_spec

def encodeAuxiliaryName (n : ℕ) (C : SlotRequirements r) (T : ErasureTree (Rank b)) :
    PlacementRecord t :=
  (Nat.pair n (Nat.pair (auxDestCode (targetSlots C)) T.shape.natCode),
    T.leaves.filterMap (encodeLeaf e t))

theorem encodeAuxiliaryName_header (n m : ℕ) (C C' : SlotRequirements r) (T U : ErasureTree (Rank b)) :
    (encodeAuxiliaryName e t n C T).1=(encodeAuxiliaryName e t m C' U).1 ↔
      n=m ∧ targetSlots C=targetSlots C' ∧ T.shape=U.shape := by
  simp only [encodeAuxiliaryName, Nat.pair_eq_pair, auxDestCode_injective.eq_iff,
    ErasureTree.natCode_inj.eq_iff]

def auxiliaryNameRow (x : RawPlacementPresentation b) (i : ℕ) : DecorationRow t :=
  fun Q=>decide (∃ n C T, AuxiliaryNameWitness D hr x i n C T ∧ encodeAuxiliaryName e t n C T=Q)

theorem auxiliaryNameRow_measurable (i : ℕ) (Q : PlacementRecord t) :
    Measurable (fun x=>auxiliaryNameRow D hr e t x i Q) := by
  apply measurable_decide_row
  refine measurableSet_exists_countable_readout _ fun n=>measurableSet_exists_countable_readout _ fun C=>
    measurableSet_exists_countable_readout _ fun T=>?_
  by_cases h : encodeAuxiliaryName e t n C T=Q
  · simpa only [h,and_true] using auxiliaryNameWitness_measurable D hr i n C T
  · simp [h]

theorem auxiliaryNameRow_match {x y : RawPlacementPresentation b}
    (hx : x∈H) (ht : r≤(e.symm t).1) (hPre : HasSameRosterBelow x y r)
    (V : ∀ _q : Before t,ℕ→ℕ→Prop)
    (hV : ∀ (q : S) (hq : e q<t) i j,
      V ⟨e q,hq⟩ i j ↔ placementLetterEq (repeatedRaw x) (repeatedRaw y) q.1 i j)
    (i j : ℕ) :
    PlacementRecord.Mutual V (auxiliaryNameRow D hr e t x i) (auxiliaryNameRow D hr e t y j) ↔
      placementLetterEq (repeatedRaw x) (repeatedRaw y) r i j := by
  have leaves {z : RawPlacementPresentation b} {k n : ℕ} {C : SlotRequirements r}
      {T : ErasureTree (Rank b)} (h : AuxiliaryNameWitness D hr z k n C T) :
      ∀ p∈T.leaves,leafLegal e t p := by
    intro p hp
    obtain ⟨hS,hLt⟩ := expansionValid_leaves D r T _ h.2 (sourceSlots_below C) p hp
    exact ⟨hS,hLt.trans_le ht⟩
  have compare {n m : ℕ} {C C' : SlotRequirements r} {T U : ErasureTree (Rank b)}
      (h : AuxiliaryNameWitness D hr x i n C T) (h' : AuxiliaryNameWitness D hr y j m C' U) :
      PlacementRecord.Match V (encodeAuxiliaryName e t n C T) (encodeAuxiliaryName e t m C' U) ↔
        (n=m ∧ targetSlots C=targetSlots C' ∧ T.shape=U.shape) ∧
          List.Forall₂ (expansionSlotMatch x y) T.leaves U.leaves := by
    exact and_congr (encodeAuxiliaryName_header e t n m C C' T U)
      (encoded_leaves_match e t V hV _ _ (leaves h) (leaves h'))
  constructor
  · intro h
    obtain ⟨n,C,T,hT⟩ := auxiliaryNameWitness_exists D hr hx i
    obtain ⟨Q,hQ,hM⟩ := h.1 _ (by
      simp only [auxiliaryNameRow,decide_eq_true_eq]
      exact ⟨n,C,T,hT,rfl⟩)
    simp only [auxiliaryNameRow,decide_eq_true_eq] at hQ
    obtain ⟨m,C',U,hU,rfl⟩ := hQ
    obtain ⟨⟨rfl,hD,hShape⟩,hLeaf⟩ := (compare hT hU).mp hM
    exact auxiliaryNameWitness_detect D hr hPre hT hU hD hShape hLeaf
  · intro h
    constructor
    · intro P hP
      simp only [auxiliaryNameRow,decide_eq_true_eq] at hP
      obtain ⟨n,C,T,hT,rfl⟩ := hP
      obtain ⟨C',U,hU,hD,hShape,hLeaf⟩ := auxiliaryNameWitness_transport D hr hPre h hT
      refine ⟨encodeAuxiliaryName e t n C' U,?_,(compare hT hU).mpr ⟨⟨rfl,hD,hShape⟩,hLeaf⟩⟩
      simp only [auxiliaryNameRow,decide_eq_true_eq]
      exact ⟨n,C',U,hU,rfl⟩
    · intro Q hQ
      simp only [auxiliaryNameRow,decide_eq_true_eq] at hQ
      obtain ⟨n,C',U,hU,rfl⟩ := hQ
      obtain ⟨C,T,hT,hD,hShape,hLeaf⟩ := auxiliaryNameWitness_transport D hr hPre.flip
        (letterEq_flip _ _ _ _ _ h) hU
      refine ⟨encodeAuxiliaryName e t n C T,?_,(compare hT hU).mpr
        ⟨⟨rfl,hD.symm,hShape.symm⟩,expansionSlotList_flip y x hLeaf⟩⟩
      simp only [auxiliaryNameRow,decide_eq_true_eq]
      exact ⟨n,C,T,hT,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.auxiliaryNameRow_match
