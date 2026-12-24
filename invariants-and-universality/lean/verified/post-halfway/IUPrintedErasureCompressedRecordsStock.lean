import IUPrintedErasureExpansionComparisonStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)}
variable (e : S ≃o Rank c) (t : Rank c)

def leafLegal (p : RawSlot b) : Prop := p.1∈S ∧ p.1.1<(e.symm t).1.1

def encodeLeaf (p : RawSlot b) : Option (PlacementReference t) :=
  if h : leafLegal e t p then
    some (⟨e ⟨p.1,h.1⟩,show e ⟨p.1,h.1⟩ < t from by
      simpa only [e.apply_symm_apply] using e.strictMono
        (show (⟨p.1,h.1⟩ : S)<e.symm t from h.2)⟩,p.2)
  else none

theorem encodeLeaf_exact (q : S) (h : q.1.1<(e.symm t).1.1) (i : ℕ) :
    encodeLeaf e t (q.1,i)=some (⟨e q,by
      rw [←e.apply_symm_apply t]
      exact e.strictMono h⟩,i) := by
  have hs : leafLegal e t (q.1,i) := ⟨q.2,h⟩
  simp only [encodeLeaf,dite_eq_left hs]

def recordSlots {r : Rank b} (P : PlacementRecord r) : List (RawSlot b) :=
  P.2.map fun p=>(p.1.1,p.2)

theorem recordSlots_below {r : Rank b} (P : PlacementRecord r) :
    (ExpansionTask.many (recordSlots P)).below r := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact q.1.2

theorem recordSlots_match {r : Rank b} {x y : RawPlacementPresentation b} (P Q : PlacementRecord r) :
    PlacementRecord.Match (fun q=>placementLetterEq (repeatedRaw x) (repeatedRaw y) q.1) P Q ↔
    P.1=Q.1 ∧ List.Forall₂ (expansionSlotMatch x y) (recordSlots P) (recordSlots Q) := by
  unfold PlacementRecord.Match recordSlots
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply and_congr_right'
  exact ⟨fun h=>h.imp fun _ _ h=>⟨congrArg Subtype.val h.1,h.2⟩,
    fun h=>h.imp fun _ _ h=>⟨Subtype.ext h.1,h.2⟩⟩

variable [Countable (Rank b)]

def encodeRecord (P : PlacementRecord (e.symm t).1) (T : ErasureTree (Rank b)) :
    PlacementRecord t :=
  (Nat.pair P.1 T.shape.natCode,T.leaves.filterMap (encodeLeaf e t))

theorem encodeRecord_tag_iff (P Q : PlacementRecord (e.symm t).1) (T U : ErasureTree (Rank b)) :
    (encodeRecord e t P T).1=(encodeRecord e t Q U).1 ↔ P.1=Q.1 ∧ T.shape=U.shape := by
  simp only [encodeRecord,Nat.pair_eq_pair,ErasureTree.natCode_inj.eq_iff]

variable {H : Set (RawPlacementPresentation b)} (D : ErasureReaders H S)

def compressedRaw (x : RawPlacementPresentation b) : RawPlacementPresentation c :=
  fun t i W=> decide (∃ P : PlacementRecord (e.symm t).1,∃ T : ErasureTree (Rank b),
    repeatedRaw x (e.symm t).1 i P=true ∧ expansionValid D x T (.many (recordSlots P)) ∧
      encodeRecord e t P T=W)

theorem compressedRaw_read (x : RawPlacementPresentation b) (t : Rank c) (i : ℕ)
    (W : PlacementRecord t) :
    compressedRaw e D x t i W=true ↔
      ∃ P : PlacementRecord (e.symm t).1,∃ T : ErasureTree (Rank b),
        repeatedRaw x (e.symm t).1 i P=true ∧ expansionValid D x T (.many (recordSlots P)) ∧
          encodeRecord e t P T=W :=
  by simp [compressedRaw]

theorem compressedRaw_measurable : Measurable (compressedRaw e D) := by
  refine Measurable.of_eval fun t=>Measurable.of_eval fun i=>Measurable.of_eval fun W=>?_ 
  let A : Set (RawPlacementPresentation b) :=
    {x | ∃ P : PlacementRecord (e.symm t).1,∃ T : ErasureTree (Rank b),
        repeatedRaw x (e.symm t).1 i P=true ∧ expansionValid D x T (.many (recordSlots P)) ∧
          encodeRecord e t P T=W}
  have ha : MeasurableSet A := by
    refine measurableSet_exists_countable_readout _ fun P=>measurableSet_exists_countable_readout _ fun T=>?_
    by_cases hW : encodeRecord e t P T=W
    · simp only [hW,and_true]
      exact (raw_record_read_measurable repeatedRaw_measurable _ _ _).inter
        (expansionValid_measurable D T _)
    · simp [hW]
  have he : (fun x=>compressedRaw e D x t i W) = A.piecewise (fun _=>true) (fun _=>false) := by
    funext x
    by_cases h : x∈A <;> simp [A,compressedRaw,Set.piecewise] at h ⊢
  rw [he]
  exact Measurable.piecewise ha measurable_const measurable_const

omit [Countable (Rank b)] in
theorem encoded_leaves_match {x y : RawPlacementPresentation b}
    (V : ∀ _q : Before t,ℕ→ℕ→Prop)
    (hV : ∀ (q : S) (hq : e q<t) i j,
      V ⟨e q,hq⟩ i j ↔ placementLetterEq (repeatedRaw x) (repeatedRaw y) q.1 i j)
    (l m : List (RawSlot b)) (hl : ∀ p∈l,leafLegal e t p) (hm : ∀ p∈m,leafLegal e t p) :
    List.Forall₂ (PlacementReference.Match V) (l.filterMap (encodeLeaf e t)) (m.filterMap (encodeLeaf e t)) ↔
      List.Forall₂ (expansionSlotMatch x y) l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp
    | cons p m =>
      obtain ⟨q,i⟩ := p
      obtain ⟨hS,hq⟩ := hm (q,i) List.mem_cons_self
      simp [encodeLeaf_exact e t ⟨q,hS⟩ hq i]
  | cons p l ih =>
    obtain ⟨q,i⟩ := p
    obtain ⟨hqS,hq⟩ := hl (q,i) List.mem_cons_self
    cases m with
    | nil => simp [encodeLeaf_exact e t ⟨q,hqS⟩ hq i]
    | cons z m =>
      obtain ⟨s,j⟩ := z
      obtain ⟨hsS,hs⟩ := hm (s,j) List.mem_cons_self
      rw [List.filterMap_cons,List.filterMap_cons,encodeLeaf_exact e t ⟨q,hqS⟩ hq i,
        encodeLeaf_exact e t ⟨s,hsS⟩ hs j]
      simp only [List.forall₂_cons]
      apply and_congr _ (ih m (fun p hp=>hl p (List.mem_cons_of_mem _ hp))
        (fun p hp=>hm p (List.mem_cons_of_mem _ hp)))
      by_cases h : q=s
      · subst s
        exact (and_iff_right_of_imp (fun _=>rfl)).trans
          ((hV ⟨q,hqS⟩ _ i j).trans (and_iff_right_of_imp (fun _=>rfl)).symm)
      · refine ⟨fun hM=>?_,fun hM=>False.elim (h hM.1)⟩
        apply False.elim
        exact h (congrArg Subtype.val (e.injective (congrArg Subtype.val hM.1)))

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.compressedRaw_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.encoded_leaves_match
