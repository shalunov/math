import IUPrintedErasureCompressedRecordsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)}
variable [Countable (Rank b)] {H : Set (RawPlacementPresentation b)}

def LetterLe (x y : RawPlacementPresentation b) (q : Rank b) (i j : ℕ) : Prop :=
  ∀ P,x q i P=true→∃ Q,y q j Q=true ∧
    PlacementRecord.Match (fun t=>placementLetterEq x y t.1) P Q

theorem letterEq_iff_letterLe {a : Ordinal.{u}} (x y : RawPlacementPresentation a)
    (q : Rank a) (i j : ℕ) :
    placementLetterEq x y q i j ↔ LetterLe x y q i j ∧ LetterLe y x q j i := by
  rw [placementLetterEq_unfold]
  refine and_congr_right' ⟨fun h Q hQ=>?_,fun h Q hQ=>?_⟩
  · obtain ⟨P,hP,hM⟩ := h Q hQ
    exact ⟨P,hP,recordMatch_flip (fun t i j=>letterEq_flip x y t.1 i j) hM⟩
  · obtain ⟨P,hP,hM⟩ := h Q hQ
    exact ⟨P,hP,recordMatch_flip (fun t i j=>letterEq_flip y x t.1 i j) hM⟩

omit [Countable (Rank b)] in
theorem HasSameRosterBelow.flip {x y : RawPlacementPresentation b} {r : Rank b}
    (h : HasSameRosterBelow x y r) : HasSameRosterBelow y x r := fun q=>(h q).symm

variable (e : S ≃o Rank c) (D : ErasureReaders H S)

theorem compressedLetterLe_iff {x y : RawPlacementPresentation b} (hx : x∈H)
    (t : Rank c) (hPre : HasSameRosterBelow x y (e.symm t).1)
    (hIH : ∀ q : Before t,∀ i j,
      placementLetterEq (compressedRaw e D x) (compressedRaw e D y) q.1 i j ↔
      placementLetterEq (repeatedRaw x) (repeatedRaw y) (e.symm q.1).1 i j)
    (i j : ℕ) :
    LetterLe (compressedRaw e D x) (compressedRaw e D y) t i j ↔
    LetterLe (repeatedRaw x) (repeatedRaw y) (e.symm t).1 i j := by
  let r := (e.symm t).1
  let V (q : Before t) := placementLetterEq (compressedRaw e D x) (compressedRaw e D y) q.1
  have hV (q : S) (hq : e q<t) (i j : ℕ) :
      V ⟨e q,hq⟩ i j ↔ placementLetterEq (repeatedRaw x) (repeatedRaw y) q.1 i j := by
    simpa only [e.symm_apply_apply] using hIH ⟨e q,hq⟩ i j
  have leavesOK {z : RawPlacementPresentation b} {P : PlacementRecord r} {T : ErasureTree (Rank b)}
      (hT : expansionValid D z T (.many (recordSlots P))) : ∀ p∈T.leaves,leafLegal e t p :=
    expansionValid_leaves D r T _ hT (recordSlots_below P)
  constructor
  · intro h P hP
    obtain ⟨T,hT⟩ := expansionForest_exists D x (recordSlots P) (fun p _=>
      expansionTerm_exists D hx p.1 p.2)
    obtain ⟨W,hW,hM⟩ := h (encodeRecord e t P T) ((compressedRaw_read e D x t i _).mpr
      ⟨P,T,hP,hT,rfl⟩)
    obtain ⟨Q,U,hQ,hU,rfl⟩ := (compressedRaw_read e D y t j W).mp hW
    have hTag := (encodeRecord_tag_iff e t P Q T U).mp hM.1
    have hLeaf := (encoded_leaves_match e t V hV T.leaves U.leaves (leavesOK hT) (leavesOK hU)).mp hM.2
    have hSlots := expansion_detect D r hPre T U (.many (recordSlots P)) (.many (recordSlots Q))
      (recordSlots_below P) hT hU hTag.2 hLeaf
    exact ⟨Q,hQ,(recordSlots_match P Q).mpr ⟨hTag.1,hSlots⟩⟩
  · intro h W hW
    obtain ⟨P,T,hP,hT,rfl⟩ := (compressedRaw_read e D x t i W).mp hW
    obtain ⟨Q,hQ,hM⟩ := h P hP
    have hSlots := (recordSlots_match P Q).mp hM
    obtain ⟨U,hU,hShape,hLeaf⟩ := expansion_transfer D r hPre T
      (.many (recordSlots P)) (.many (recordSlots Q)) (recordSlots_below P) hSlots.2 hT
    refine ⟨encodeRecord e t Q U,(compressedRaw_read e D y t j _).mpr ⟨Q,U,hQ,hU,rfl⟩,
      (encodeRecord_tag_iff e t P Q T U).mpr ⟨hSlots.1,hShape⟩,?_⟩
    exact (encoded_leaves_match e t V hV _ _ (leavesOK hT) (leavesOK hU)).mpr hLeaf

theorem compressedLetterEq_iff (t : Rank c) :
    ∀ x∈H,∀ y∈H,HasSameRosterBelow x y (e.symm t).1→∀ i j,
    placementLetterEq (compressedRaw e D x) (compressedRaw e D y) t i j ↔
    placementLetterEq (repeatedRaw x) (repeatedRaw y) (e.symm t).1 i j := by
  induction t using (placementRankWF c).induction with
  | h t ih =>
    intro x hx y hy hPre i j
    have old (q : Before t) : (e.symm q.1).1.1≤(e.symm t).1.1 := (e.symm.monotone q.2.le : _)
    rw [letterEq_iff_letterLe,letterEq_iff_letterLe]
    exact and_congr
      (compressedLetterLe_iff e D hx t hPre (fun q=>ih q.1 q.2 x hx y hy (hPre.down (old q))) i j)
      (compressedLetterLe_iff e D hy t hPre.flip (fun q=>ih q.1 q.2 y hy x hx (hPre.flip.down (old q))) j i)

theorem compressedRosterLe_iff (t : Rank c) {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    (hPre : HasSameRosterBelow x y (e.symm t).1) :
    PlacementRosterLe (compressedRaw e D x) (compressedRaw e D y) t ↔
      PlacementRosterLe x y (e.symm t).1 := by
  rw [← repeated_rosterLe x y (e.symm t).1]
  exact ⟨fun h i=>by obtain ⟨j,hj⟩ := h i; exact ⟨j,(compressedLetterEq_iff e D t x hx y hy hPre i j).mp hj⟩,
    fun h i=>by obtain ⟨j,hj⟩ := h i; exact ⟨j,(compressedLetterEq_iff e D t x hx y hy hPre i j).mpr hj⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.compressedLetterEq_iff
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.compressedRosterLe_iff
