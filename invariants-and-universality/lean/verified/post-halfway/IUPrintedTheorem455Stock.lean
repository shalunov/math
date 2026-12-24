import IUPrintedErasureRecordDegreeStock
import IUPrintedErasureOuterComparisonStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
variable {b : Ordinal.{u}} [Countable (Rank b)]

theorem generalRecords_read_I (L : LadderSystem.{u}) :
    Reads (@PlacementEq b) (IntervalCode L b) := by
  by_cases h : b=0
  · rw [IntervalCode,ite_eq_left h]
    refine ⟨fun _=>Trivial.point,measurable_const,fun _ _=>⟨fun _=>Trivial.equiv.refl _,fun _ q=>?_⟩⟩
    rcases q with ⟨z,hz⟩
    have hz' : z < b := hz
    exact (not_lt_zero (Eq.mp (congrArg (fun w : Ordinal.{u}=>z<w) h) hz')).elim
  · rw [IntervalCode,ite_eq_right h]
    let R (q : Rank b) (x y : RawPlacementPresentation b) :=
      PlacementRosterLe x y q ∧ PlacementRosterLe y x q
    have rr (q : Rank b) : Reads (R q) (FS L (q.1+1)) := by
      rw [fs_add_one]
      exact (readsRoster (readsGeneralRecordLetter L q)).congr (fun x y=>
        and_congr_right' ⟨fun h j=>by
          obtain ⟨i,hi⟩ := h j
          exact ⟨i,letterEq_flip _ _ _ _ _ hi⟩,fun h j=>by
            obtain ⟨i,hi⟩ := h j
            exact ⟨i,letterEq_flip _ _ _ _ _ hi⟩⟩)
    have r' (q : Rank b) : Reads (R q) (FS L b) :=
      (rr q).trans (fsMono L b inferInstance (q.1+1) (by
        rw [← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt q.2))
    exact readsCountableSame _ (fsAbsorbs L _) R r'

/-- Literal membership bits ignore the enumeration of extensional letters
and of their arguments. This is the manuscript's record convention. -/
def ExtensionalRecordBits (x : RawPlacementPresentation b) : Prop :=
  ∀ r i j,placementLetterEq x x r i j → ∀ P Q,
    PlacementRecord.Match (fun q=>placementLetterEq x x q.1) P Q → x r i P=x r j Q

omit [Countable (Rank b)] in
theorem saturatedRaw_extensionalBits (x : RawPlacementPresentation b) :
    ExtensionalRecordBits (saturatedRaw x) := by
  intro r i j h P Q hM
  have h' := (saturatedRaw_letterEq_both x x r i j).mp h
  have hM' : PlacementRecord.Match (fun q=>placementLetterEq x x q.1) P Q :=
    ⟨hM.1,hM.2.imp fun _ _ h=>⟨h.1,(saturatedRaw_letterEq_both x x _ _ _).mp h.2⟩⟩
  rw [Bool.eq_iff_iff]
  simpa only [saturatedRaw,decide_eq_true_eq] using normalizedMember_transport x x r i j h' hM'

omit [Countable (Rank b)] in
theorem rosterLe_saturated (x y : RawPlacementPresentation b) (r : Rank b) :
    PlacementRosterLe (saturatedRaw x) (saturatedRaw y) r ↔ PlacementRosterLe x y r := by
  simp only [PlacementRosterLe,saturatedRaw_letterEq_both]

omit [Countable (Rank b)] in
theorem placementEq_saturated (x y : RawPlacementPresentation b) :
    PlacementEq (saturatedRaw x) (saturatedRaw y) ↔ PlacementEq x y := by
  simp only [PlacementEq,rosterLe_saturated]

omit [Countable (Rank b)] in
theorem firstDifference_saturated (x y : RawPlacementPresentation b) (r : Rank b) :
    PlacementFirstDifference (saturatedRaw x) (saturatedRaw y) r ↔ PlacementFirstDifference x y r := by
  simp only [PlacementFirstDifference,rosterLe_saturated]

structure PrintedErasingLevelsConclusion (H : Set (RawPlacementPresentation b)) (S : Set (Rank b))
    (L : LadderSystem.{u+1}) where
  compressed : RawPlacementPresentation b → RawPlacementPresentation (retainedOrderType S)
  compressed_measurable : Measurable compressed
  compressed_extensional : ∀ x, ExtensionalRecordBits (compressed x)
  comparison_iff : ∀ x∈H,∀ y∈H,PlacementEq x y ↔ PlacementEq (compressed x) (compressed y)
  degree_readout :
    Reads (fun x y=>PlacementEq (compressed x) (compressed y)) (IntervalCode L (retainedOrderType S))
  first_difference_and_inclusions :
    ∀ x∈H,∀ y∈H,∀ r : Rank b,PlacementFirstDifference x y r→
      ∃ hr : r∈S,
        let t := retainedRankIso S ⟨r,hr⟩
        t.1=Ordinal.type ((· < ·) : Iio (⟨r,hr⟩ : S) → Iio (⟨r,hr⟩ : S) → Prop) ∧
        PlacementFirstDifference (compressed x) (compressed y) t ∧
          (PlacementRosterLe (compressed x) (compressed y) t ↔ PlacementRosterLe x y r) ∧
          (PlacementRosterLe (compressed y) (compressed x) t ↔ PlacementRosterLe y x r)

/-- Theorem 4.5.5 (tf:erase), at the printed countable-height scope:
an analytic family of original finite-record presentations, arbitrary
retained rank set meeting all actual first differences. The degree
and the actual changed first-difference and both inclusions are bound
to the same Borel compression. -/
theorem printed_erasing_levels_4_5_5 (H : Set (RawPlacementPresentation b)) (S : Set (Rank b))
    (hH : AnalyticSet H)
    (hS : ∀ x∈H,∀ y∈H,∀ (r : Rank b), PlacementFirstDifference x y r → (r ∈ S))
    (L : LadderSystem.{u+1}) : Nonempty (PrintedErasingLevelsConclusion H S L) := by
  obtain ⟨D⟩ := erasureReaders_exists hH hS
  let e := retainedRankIso S
  let : Countable (Rank (retainedOrderType S)) := e.symm.injective.countable
  let F := saturatedRaw ∘ compressedRaw e D
  have hF : Measurable F := saturatedRaw_measurable.comp (compressedRaw_measurable e D)
  refine ⟨⟨F,hF,fun x=>saturatedRaw_extensionalBits (compressedRaw e D x),?_,
    (generalRecords_read_I L).comp F hF,?_⟩⟩
  · intro x hx y hy
    simpa only [F,Function.comp_apply,placementEq_saturated] using
      compressed_equivalence e D hx hy (hS x hx y hy)
  · intro x hx y hy r hr
    let hrS := hS x hx y hy r hr
    refine ⟨hrS,retainedRankIso_cut ⟨r,hrS⟩,?_⟩
    simpa only [F,Function.comp_apply,firstDifference_saturated,rosterLe_saturated] using
      compressed_firstDifference e D hx hy hrS hr

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.printed_erasing_levels_4_5_5
