import Tagged
import Manthe.Adapter
import Steifer.NativeRange

open Set Function MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

theorem printed_countable_base_smooth_fiber_counterexample_original_raw :
    ∃ (W : Type) (mW : MeasurableSpace W), letI := mW
      ∃ E : W → W → Prop, ∃ h : W → Cantor,
        StandardBorelSpace W ∧ Equivalence E ∧
        MeasurableSet {p : W × W | E p.1 p.2} ∧
        (∀ w : W, {v : W | E v w}.Countable) ∧
        Equivalence actualTapeDegreeSame ∧
        MeasurableSet {p : Cantor × Cantor | actualTapeDegreeSame p.1 p.2} ∧
        (∀ y : Cantor, {x : Cantor | actualTapeDegreeSame x y}.Countable) ∧
        Measurable h ∧ (∀ p q, E p q → actualTapeDegreeSame (h p) (h q)) ∧
        (∀ y : Cantor,
          let F := {p : W // actualTapeDegreeSame (h p) y}
          (∃ f : F → ℕ, Measurable f ∧ ∀ p q, E p.val q.val ↔ f p = f q) ∧
          (∃ f : ℕ → F, Measurable f ∧ ∀ n m, n = m ↔ E (f n).val (f m).val)) ∧
        ¬ ∃ f : W → Cantor × ℝ, Measurable f ∧
          ∀ p q, E p q ↔ actualTapeDegreeSame (f p).1 (f q).1 ∧ (f p).2 = (f q).2 := by
  let _ : Countable FreeTwo := freeTwoNames_index_countable
  have hMap (p q : RawTagged9416Domain) (hx : rawTagged9416Rel p q) :
      actualTapeDegreeSame (rawTagged9416Forget_actual p) (rawTagged9416Forget_actual q) :=
    rawWeakFreeTwoTape_is_actual_turing_hom p.1 q.1 hx.1
  have hClasses (w : RawTagged9416Domain) : {v : RawTagged9416Domain | rawTagged9416Rel v w}.Countable :=
    (rawTagged9416Fibre_countable_actual originalRaw_actualTapeDegreeSame_countable
      (rawTagged9416Forget_actual w)).mono (fun {_} hv => hMap _ w hv)
  exact ⟨RawTagged9416Domain, inferInstance, rawTagged9416Rel, rawTagged9416Forget_actual,
    inferInstance, rawTagged9416Rel_equivalence_actual,
    rawTagged9416Rel_borel_actual originalRaw_freeTwoShiftOrbit_borel, hClasses,
    originalRaw_actualTapeDegreeSame_equivalence, originalRaw_actualTapeDegreeSame_borel,
    originalRaw_actualTapeDegreeSame_countable, rawWeakFreeTwoTape_measurable.comp measurable_fst, hMap,
    rawTagged9416Fibre_both_natural_reductions_actual originalRaw_actualTapeDegreeSame_countable,
    rawTagged9416_not_base_times_equality
      SteiferActualColumns.actualSteiferNativeRangeCofinality_from_actualDecoder
      actualBorelBinaryDeterminacy_from_pinned_Manthe⟩

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.printed_countable_base_smooth_fiber_counterexample_original_raw
