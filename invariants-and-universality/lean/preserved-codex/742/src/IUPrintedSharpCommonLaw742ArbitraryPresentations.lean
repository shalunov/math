import IUPrintedSharpCommonLaw742PresentationTransport

/-! Theorem 7.4.2 in arbitrary presentations of both degrees.
Use the same ladder for a, b, the threshold and all coordinate cuts. -/

open Set Ordinal
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe v w
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]

/-- The constructor of the printed interval theorem supplies the two
reductions between the actual diagram and the FS presentation. -/
theorem actual_top_bireductions_to_presentation {a : Ordinal.{0}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0 < a)
    (P : Setoid A)
    (src : Chapter1.Reduces (FS M.L a).rel P.r ∧ Chapter1.Reduces P.r (FS M.L a).rel) :
    Chapter1.Reduces (actualRawPrefixSetoid M hc a).r P.r ∧
      Chapter1.Reduces P.r (actualRawPrefixSetoid M hc a).r := by
  have down : Chapter1.Reduces (ActualPrefix M a) (FS M.L a).rel :=
    (M.initial a ha le_rfl).2
  have up : Chapter1.Reduces (FS M.L a).rel (ActualPrefix M a) :=
    (M.initial a ha le_rfl).1
  exact ⟨down.trans src.1, src.2.trans up⟩

/-- Arbitrary presentations of the original source and copy.
Both the sharp product threshold and the exact cut obstruction persist. -/
theorem printed_sharp_simultaneous_optimization_7_4_2_in_any_presentations
    {a b : Ordinal.{0}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (hb : 0 < b) (hba : b ≤ a)
    (P : Setoid A) (L : Setoid Z)
    (src : Chapter1.Reduces (FS M.L a).rel P.r ∧ Chapter1.Reduces P.r (FS M.L a).rel)
    (copy : Chapter1.Reduces (FS M.L b).rel L.r ∧ Chapter1.Reduces L.r (FS M.L b).rel)
    {I : Type v} [Countable I] [Nonempty I]
    (Y : I → Type w) [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    [∀ i, Nonempty (Y i)] (H : ∀ i, Setoid (Y i)) (hA : ∀ i, AnalyticBorelGraph (H i).r) :
    (AllOriginalSystemsHaveJointOptimum Y H P L ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel
        (ProductComparator (fun i => (H i).r))) ∧
    (¬ AllOriginalSystemsHaveJointOptimum Y H P L ↔
      ∃ j : I → Ordinal.{0}, (∀ i, j i ≤ badCutThreshold a b) ∧
        Chapter1.cut j univ = badCutThreshold a b ∧
        ∀ i, Chapter1.Reduces (IntervalCode M.L (j i)).rel (H i).r) := by
  have e : AllOriginalSystemsHaveJointOptimum Y H
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) ↔
      AllOriginalSystemsHaveJointOptimum Y H P L :=
    allOriginalSystemsHaveJointOptimum_iff_of_bireductions
      (actual_top_bireductions_to_presentation M hc (hb.trans_le hba) P src) copy
  rw [← e]
  exact printed_sharp_simultaneous_optimization_7_4_2 M hc hb hba Y H hA

/-- Arbitrary presentations, one shared observation and one analytic
target for the whole nonempty countable family. -/
theorem printed_sharp_simultaneous_optimization_one_shared_7_4_2_in_any_presentations
    {a b : Ordinal.{0}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (hb : 0 < b) (hba : b ≤ a)
    (P : Setoid A) (L : Setoid Z)
    (src : Chapter1.Reduces (FS M.L a).rel P.r ∧ Chapter1.Reduces P.r (FS M.L a).rel)
    (copy : Chapter1.Reduces (FS M.L b).rel L.r ∧ Chapter1.Reduces L.r (FS M.L b).rel)
    {I : Type v} [Countable I] [Nonempty I]
    {Y : Type w} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (H : Setoid Y) (hA : AnalyticBorelGraph H.r) :
    AllOriginalSystemsHaveOneSharedOptimum P L H I ↔
      ¬ Chapter1.Reduces (FS M.L (badCutThreshold a b)).rel H.r := by
  have e : AllOriginalSystemsHaveOneSharedOptimum
      (actualRawPrefixSetoid M hc a) (actualFSSetoid M.L b) H I ↔
      AllOriginalSystemsHaveOneSharedOptimum P L H I :=
    allOriginalSystemsHaveOneSharedOptimum_iff_of_bireductions
      (actual_top_bireductions_to_presentation M hc (hb.trans_le hba) P src) copy
  rw [← e]
  exact printed_sharp_simultaneous_optimization_one_shared_7_4_2 M hc hb hba H hA

end

#check printed_sharp_simultaneous_optimization_7_4_2_in_any_presentations
#check printed_sharp_simultaneous_optimization_one_shared_7_4_2_in_any_presentations
#print axioms actual_top_bireductions_to_presentation
#print axioms printed_sharp_simultaneous_optimization_7_4_2_in_any_presentations
#print axioms printed_sharp_simultaneous_optimization_one_shared_7_4_2_in_any_presentations

end InvariantsUniversality.Transport.SharpCommonLaw742
