import IUAnalyticBairePullback
import Mathlib.MeasureTheory.Measure.Basic

/-! Completion of the range of a continuous Baire parametrization.
Each prefix has a measurable envelope. Outside the countable union of
exceptional sets, any point in the root envelope admits a coherent branch. -/

open Set Filter MeasureTheory
open InvariantsUniversality.Chapter4.AnalyticBaire
open scoped Classical

namespace InvariantsUniversality.Resampling.Collision
noncomputable section

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem completed_analytic (μ : Measure X) [IsFiniteMeasure μ] {S : Set X}
    (a : AnalyticSet S) : NullMeasurableSet S μ := by
  rw [AnalyticSet] at a
  rcases a with rfl | ⟨f,hf,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let A (p : PrefixWord) := f '' wordCylinder p
  let H (p : PrefixWord) := toMeasurable μ (A p)
  have mH (p : PrefixWord) : MeasurableSet (H p) := measurableSet_toMeasurable _ _
  have hAH (p : PrefixWord) : A p ⊆ H p := subset_toMeasurable _ _
  have minimal (p : PrefixWord) (D : Set X) (md : MeasurableSet D) (h : A p ⊆ D) :
      ∀ᵐ x ∂μ, x ∈ H p → x ∈ D := by
    have e : H p ∩ D =ᵐ[μ] H p := by
      apply ae_eq_of_subset_of_measure_ge inter_subset_left _
        ((mH p).inter md).nullMeasurableSet (measure_ne_top _ _)
      change μ (toMeasurable μ (A p)) ≤ _
      rw [measure_toMeasurable]
      exact measure_mono (subset_inter (hAH p) h)
    exact e.mem_iff.mono fun _ hx hp => (hx.mpr hp).2
  have good (p : PrefixWord) : ∀ᵐ x ∂μ, x ∈ H p →
      x ∈ closure (A p) ∧ ∃ i, x ∈ H (appendDigit p i) := by
    have cover : A p ⊆ ⋃ i, H (appendDigit p i) := by
      unfold A
      rw [wordCylinder_children, image_iUnion]
      exact iUnion_mono fun i => hAH (appendDigit p i)
    filter_upwards [minimal p _ isClosed_closure.measurableSet subset_closure,
      minimal p _ (MeasurableSet.iUnion fun i => mH (appendDigit p i)) cover] with x hc hd
    exact fun hp => ⟨hc hp, mem_iUnion.mp (hd hp)⟩
  refine ⟨H firstWord, mH _, ?_⟩
  apply eventuallyEqSet_iff.mpr
  filter_upwards [eventually_countable_forall.mpr good] with x hx
  constructor
  · intro h
    apply hAH
    change x ∈ f '' wordCylinder firstWord
    rwa [wordCylinder_first, image_univ]
  · intro h
    have grow (p : PrefixWord) (hp : x ∈ H p) : ∃ i, x ∈ H (appendDigit p i) :=
      (hx p hp).2
    let b := fun n => (chosenBranch H x h grow (n+1)).val (Fin.last n)
    refine ⟨b, (continuous_prefix_closures_determine hf b x ?_).symm⟩
    intro n
    have he : (chosenBranch H x h grow n).val = fun i => b i.val :=
      funext (chosenBranch_coherent H x h grow n)
    rw [← he]
    exact (hx _ (chosenBranch H x h grow n).prop).1

end
end InvariantsUniversality.Resampling.Collision
