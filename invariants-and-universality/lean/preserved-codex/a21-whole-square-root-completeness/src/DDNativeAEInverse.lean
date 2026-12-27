import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

noncomputable section
open Function Set MeasureTheory Filter

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

theorem ae_measurable_inverse_of_injOn {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y] [MeasurableEq Y] [Nonempty X]
    {μ : Measure X} {f : X → Y} (hf : Measurable f) {S : Set X}
    (hS : MeasurableSet S) (hfull : ∀ᵐ x ∂μ, x ∈ S) (hinj : Set.InjOn f S) :
    ∃ g : Y → X, MeasurePreserving g (μ.map f) μ ∧
      (∀ᵐ x ∂μ, g (f x) = x) ∧ (∀ᵐ y ∂μ.map f, f (g y) = y) := by
  let : StandardBorelSpace S := hS.standardBorel
  let fS : S → Y := f ∘ Subtype.val
  have mfS : Measurable fS := hf.comp measurable_subtype_coe
  have ifS : Injective fS := by
    intro x y h
    exact Subtype.ext (hinj x.property y.property h)
  have emb := mfS.measurableEmbedding ifS
  obtain ⟨g,hg,hgf⟩ := emb.exists_measurable_extend measurable_subtype_coe
    (fun (_ : Y) => inferInstanceAs (Nonempty X))
  have H : ∀ᵐ x ∂μ, g (f x) = x := by
    filter_upwards [hfull] with x hx
    exact congrFun hgf ⟨x,hx⟩
  refine ⟨g,⟨hg,?_⟩,H,?_⟩
  · rw [Measure.map_map hg hf]
    exact (Measure.map_congr H).trans (Measure.map_id (μ:=μ))
  · have he : MeasurableSet {y | f (g y) = y} := measurableSet_eq_fun (hf.comp hg) measurable_id
    apply (ae_map_iff hf.aemeasurable he).mpr
    filter_upwards [H] with x hx
    exact congrArg f hx

#print axioms ae_measurable_inverse_of_injOn
end ToralAbC.Nested.Descent.Shift.Paired.Native
