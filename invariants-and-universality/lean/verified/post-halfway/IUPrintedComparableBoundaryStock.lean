import IUPrintedComparableNameDecorationStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)}
variable {H : Set (RawPlacementPresentation b)} [Countable (Rank b)] [Countable (Rank c)]
variable [Nonempty (NameFlagDescription b)]
variable (e : S ≃o Rank c) (D : ErasureReaders H S)

omit [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem rawSlot_list_has_max {l : List (RawSlot b)} (h : l≠[]) :
    ∃ q∈l,∀ p∈l,p.1.1≤q.1.1 := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons p l ih =>
    by_cases hl : l=[]
    · subst l
      exact ⟨p,List.mem_cons_self,by simp⟩
    obtain ⟨q,hq,h⟩ := ih hl
    rcases le_total p.1.1 q.1.1 with he|he
    · exact ⟨q,List.mem_cons_of_mem _ hq,fun t ht=>by
        rcases List.mem_cons.mp ht with rfl|ht
        · exact he
        · exact h t ht⟩
    · exact ⟨p,List.mem_cons_self,fun t ht=>by
        rcases List.mem_cons.mp ht with rfl|ht
        · exact le_rfl
        · exact (h t ht).trans he⟩

omit [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem sourceSlot_has_decorationLeaf (t : Rank c) (p : RawSlot b)
    (hp : p.1∈S) (h : e ⟨p.1,hp⟩≤t) :
    ∃ P : DecorationLeaf t, sourceFromRetainedSlot e (P.raw t)=p := by
  rcases p with ⟨q,i⟩
  rcases h.eq_or_lt with he|hl
  · refine ⟨.inr i,?_⟩
    change ((e.symm t).1,i)=(q,i)
    rw [← he,e.symm_apply_apply]
  · refine ⟨.inl (⟨e ⟨q,hp⟩,hl⟩,i),?_⟩
    simp [sourceFromRetainedSlot,DecorationLeaf.raw]

omit [Countable (Rank b)] [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem sourceSlots_have_decorationLeaves (t : Rank c) (l : List (RawSlot b))
    (h : ∀ p∈l,∃ hp : p.1∈S,e ⟨p.1,hp⟩≤t) :
    ∃ L : List (DecorationLeaf t),
      L.map (sourceFromRetainedSlot e ∘ DecorationLeaf.raw t)=l := by
  induction l with
  | nil=>exact ⟨[],rfl⟩
  | cons p l ih=>
    obtain ⟨hp,hle⟩ := h p List.mem_cons_self
    obtain ⟨P,hP⟩ := sourceSlot_has_decorationLeaf e t p hp hle
    obtain ⟨L,hL⟩ := ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))
    exact ⟨P::L,congrArg₂ List.cons hP hL⟩

omit [Countable (Rank c)] [Nonempty (NameFlagDescription b)] in
theorem compressed_both_before {x y : RawPlacementPresentation b} {r : Rank b}
    (hx : x∈H) (hy : y∈H) (hPre : HasSameRosterBelow x y r)
    (q : Rank c) (hq : (e.symm q).1.1<r.1) :
    PlacementRosterLe (compressedRaw e D x) (compressedRaw e D y) q ∧
      PlacementRosterLe (compressedRaw e D y) (compressedRaw e D x) q := by
  have h := hPre ⟨(e.symm q).1,hq⟩
  exact ⟨(compressedRosterLe_iff e D q hx hy (hPre.down hq.le)).mpr ((repeated_rosterLe _ _ _).mp h.1),
    (compressedRosterLe_iff e D q hy hx (hPre.down hq.le).flip).mpr ((repeated_rosterLe _ _ _).mp h.2)⟩

def DecorationBoundary (K : DecorationData c (RawPlacementPresentation b) (NameFlagDescription b))
    (x y : RawPlacementPresentation b) (t : Rank c) : Prop :=
  (∀ q : Rank c,q.1<t.1→PlacementRosterLe (K.underlying x) (K.underlying y) q ∧
    PlacementRosterLe (K.underlying y) (K.underlying x) q) ∧
  (¬PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) t ∧
    ¬PlacementRosterLe (decoratedRaw K y) (decoratedRaw K x) t)

theorem DecorationBoundary.flip {K : DecorationData c (RawPlacementPresentation b) (NameFlagDescription b)}
    {x y : RawPlacementPresentation b} {t : Rank c} (h : DecorationBoundary K x y t) :
    DecorationBoundary K y x t := ⟨fun q hq=>(h.1 q hq).symm,h.2.symm⟩

theorem flagCreatesBoundary {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    (t : Rank c) (d : NameFlagDescription b) (l m : List (DecorationLeaf t))
    (hOld : ∀ q : Rank c,q.1<t.1→PlacementRosterLe (compressedRaw e D x) (compressedRaw e D y) q ∧
      PlacementRosterLe (compressedRaw e D y) (compressedRaw e D x) q)
    (hM : List.Forall₂ (decorationLeafEq (nameDecoration e D) x y t) l m)
    (hL : expandedNameOccurs D x d (l.map (sourceFromRetainedSlot e ∘ DecorationLeaf.raw t)))
    (hR : ¬expandedNameOccurs D y d (m.map (sourceFromRetainedSlot e ∘ DecorationLeaf.raw t))) :
    DecorationBoundary (nameDecoration e D) x y t := by
  refine ⟨hOld,decoratedSign_makes_incomparable _ x y t
    (nameDecoration_stable e D hx t) (nameDecoration_stable e D hy t) d l m hM ?_⟩
  intro h
  change decide (expandedNameOccurs D x d ((l.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e))) =
    decide (expandedNameOccurs D y d ((m.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e))) at h
  rw [List.map_map,List.map_map,decide_eq_true hL] at h
  exact hR (of_decide_eq_true h.symm)

theorem omittedBoundary_of_missing {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    {r : Rank b} (hr : r∉S) (hc : 0<c)
    (hPre : HasSameRosterBelow x y r) (hNeg : ¬PlacementRosterLe x y r) :
    ∃ t,DecorationBoundary (nameDecoration e D) x y t := by
  obtain ⟨d,l,he,hLegal,hYes,hNo⟩ := expandedFlag_distinguishes D hx hr hPre hNeg
  by_cases hNil : l=[]
  · subst l
    let t : Rank c := ⟨0,hc⟩
    exact ⟨t,flagCreatesBoundary e D hx hy t d [] [] (fun q hq=>(not_lt_zero hq).elim)
      List.Forall₂.nil hYes (hNo [] List.Forall₂.nil)⟩
  · obtain ⟨z,hz,hm⟩ := rawSlot_list_has_max hNil
    have hs := hLegal z hz
    let t := e ⟨z.1,hs.1⟩
    have ht : (e.symm t).1.1<r.1 := by simpa [t] using hs.2
    have earlier (q : Rank c) (hq : q.1≤t.1) : (e.symm q).1.1<r.1 :=
      (show (e.symm q).1.1≤(e.symm t).1.1 from e.symm.monotone hq).trans_lt ht
    obtain ⟨L,hL⟩ := sourceSlots_have_decorationLeaves e t l (fun p hp=>
      ⟨(hLegal p hp).1,e.monotone (hm p hp)⟩)
    obtain ⟨M,hM⟩ := matchingDecorationTuple (nameDecoration e D) x y t
      (fun q hq=>(compressed_both_before e D hx hy hPre q (earlier q hq)).1) L
    have hRaw := compareNameDecoration_leaves e D hx hy t (fun q hq=>hPre.down (earlier q hq).le) hM
    rw [hL] at hRaw
    exact ⟨t,flagCreatesBoundary e D hx hy t d L M
      (fun q hq=>compressed_both_before e D hx hy hPre q (earlier q hq.le)) hM
      (hL.symm ▸ hYes) (hNo _ hRaw)⟩

theorem nameDecoration_boundary {x y : RawPlacementPresentation b}
    (hx : x∈H) (hy : y∈H) {r : Rank b} (hF : PlacementFirstDifference x y r)
    (hSelected : r∈S→¬PlacementRosterLe x y r ∧ ¬PlacementRosterLe y x r) (hc : 0<c) :
    ∃ t,DecorationBoundary (nameDecoration e D) x y t := by
  have hPre := HasSameRosterBelow.of_first hF
  by_cases hr : r∈S
  · let t := e ⟨r,hr⟩
    have hs : (e.symm t).1=r := congrArg Subtype.val (e.symm_apply_apply ⟨r,hr⟩)
    have hPre' : HasSameRosterBelow x y (e.symm t).1 := hs.symm ▸ hPre
    have hB1 := compressedRosterLe_iff e D t hx hy hPre'
    have hB2 := compressedRosterLe_iff e D t hy hx hPre'.flip
    rw [hs] at hB1 hB2
    refine ⟨t,?_,fun h=>(hSelected hr).1 (hB1.mp (decoratedRosterLe_forces_base _ _ _ _ h)),
      fun h=>(hSelected hr).2 (hB2.mp (decoratedRosterLe_forces_base _ _ _ _ h))⟩
    intro q hq
    apply compressed_both_before e D hx hy hPre q
    rw [← hs]
    exact e.symm.strictMono hq
  · by_cases hl : PlacementRosterLe x y r
    · obtain ⟨t,ht⟩ := omittedBoundary_of_missing e D hy hx hr hc hPre.flip (fun h=>hF.2 ⟨hl,h⟩)
      exact ⟨t,ht.flip⟩
    · exact omittedBoundary_of_missing e D hx hy hr hc hPre hl

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.nameDecoration_boundary
