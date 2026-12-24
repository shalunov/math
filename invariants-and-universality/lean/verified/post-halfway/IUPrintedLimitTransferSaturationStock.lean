import IUPrintedTheorem458Stock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {b : Ordinal.{u}} (beta : Rank b)

def transferSaturation (x : RawPlacementPresentation b) : RawPlacementPresentation b :=
  fun r=>if r=beta then x r else saturatedRaw x r

theorem transferSaturation_measurable [Countable (Rank b)] : Measurable (transferSaturation beta) := by
  refine Measurable.of_eval fun r=>?_
  by_cases h : r=beta
  · simpa only [transferSaturation,h,ite_true] using measurable_pi_apply r
  · simp only [transferSaturation,h,ite_false]
    exact (measurable_pi_apply r).comp (saturatedRaw_measurable (b:=b))

theorem transferSaturation_letter (x : RawPlacementPresentation b) :
    ∀ (r : Rank b) i,placementLetterEq (transferSaturation beta x) x r i i := by
  intro r
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i
    rw [placementLetterEq_unfold]
    have local_self (q : Before r) (j k : ℕ) :
        placementLetterEq (transferSaturation beta x) x q.1 j k ↔ placementLetterEq x x q.1 j k :=
      ⟨fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_flip _ _ _ _ _ (ih q.1 q.2 j)) h,
        fun h=>letterEq_trans _ _ _ _ _ _ _ (ih q.1 q.2 j) h⟩
    have local_sat (q : Before r) (j k : ℕ) :
        placementLetterEq (transferSaturation beta x) x q.1 j k ↔ placementLetterEq (saturatedRaw x) x q.1 j k :=
      (local_self q j k).trans ⟨fun h=>letterEq_trans _ _ _ _ _ _ _ (saturatedRaw_letterEq x q.1 j) h,
        fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_flip _ _ _ _ _ (saturatedRaw_letterEq x q.1 j)) h⟩
    by_cases hr : r=beta
    · simp only [transferSaturation,hr,ite_true]
      have hh := (placementLetterEq_unfold x x r i i).mp (letterEq_refl x r i)
      exact (mutual_congr_previous local_self _ _).mpr hh
    · simp only [transferSaturation,hr,ite_false]
      have hh := (placementLetterEq_unfold (saturatedRaw x) x r i i).mp (saturatedRaw_letterEq x r i)
      exact (mutual_congr_previous local_sat _ _).mpr hh

theorem transferSaturation_compare (x y : RawPlacementPresentation b) (r : Rank b) (i j : ℕ) :
    placementLetterEq (transferSaturation beta x) (transferSaturation beta y) r i j ↔
      placementLetterEq x y r i j :=
  ⟨fun h=>letterEq_trans _ _ _ _ _ _ _
      (letterEq_trans _ _ _ _ _ _ _ (letterEq_flip _ _ _ _ _ (transferSaturation_letter beta x r i)) h)
      (transferSaturation_letter beta y r j),
    fun h=>letterEq_trans _ _ _ _ _ _ _
      (letterEq_trans _ _ _ _ _ _ _ (transferSaturation_letter beta x r i) h)
      (letterEq_flip _ _ _ _ _ (transferSaturation_letter beta y r j))⟩

theorem transferSaturation_roster (x y : RawPlacementPresentation b) (r : Rank b) :
    PlacementRosterLe (transferSaturation beta x) (transferSaturation beta y) r ↔
      PlacementRosterLe x y r := by
  simp only [PlacementRosterLe,transferSaturation_compare]

def ExtensionalAt (x : RawPlacementPresentation b) (r : Rank b) : Prop :=
  ∀ i j,placementLetterEq x x r i j→∀ P Q,
    PlacementRecord.Match (fun q=>placementLetterEq x x q.1) P Q→x r i P=x r j Q

theorem transferSaturation_extensional (x : RawPlacementPresentation b) (r : Rank b) (hr : r≠beta) :
    ExtensionalAt (transferSaturation beta x) r := by
  intro i j h P Q hM
  have h' := (transferSaturation_compare beta x x r i j).mp h
  have hM' : PlacementRecord.Match (fun q=>placementLetterEq x x q.1) P Q :=
    ⟨hM.1,hM.2.imp fun _ _ h=>⟨h.1,(transferSaturation_compare beta x x _ _ _).mp h.2⟩⟩
  rw [Bool.eq_iff_iff]
  simp only [transferSaturation,hr,ite_false,saturatedRaw,decide_eq_true_eq]
  exact normalizedMember_transport x x r i j h' hM'

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferSaturation_extensional
