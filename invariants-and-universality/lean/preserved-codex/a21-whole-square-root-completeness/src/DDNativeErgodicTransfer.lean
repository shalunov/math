import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Function Filter Set MeasureTheory
namespace ToralAbC.Nested.Descent.Shift.Paired.Native

theorem preErgodic_aeSemiconj {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {A : X → X} {B : Y → Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (hA : PreErgodic A μ)
    (h : ∀ᵐ x ∂μ, f (A x) = B (f x)) : PreErgodic B ν where
  aeconst_set s hs hi := by
    rw [← hf.aeconst_preimage hs]
    apply hA.aeconst_set (hs.preimage hf.quasiMeasurePreserving)
    have H := hf.quasiMeasurePreserving.preimage_ae_eq hi
    filter_upwards [H,h] with x hx he
    change (f (A x) ∈ s) = (f x ∈ s)
    rw [he]
    exact hx

theorem inverse_aeSemiconj {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq X] {μ : Measure X} {ν : Measure Y} {A : X → X} {B : Y → Y}
    {f : X → Y} {g : Y → X} (hf : MeasurePreserving f μ ν)
    (hg : Measurable g) (hA : MeasurePreserving A μ μ) (hB : Measurable B)
    (h : Semiconj f A B) (hl : ∀ᵐ x ∂μ, g (f x) = x) :
    ∀ᵐ y ∂ν, g (B y) = A (g y) := by
  rw [← hf.map_eq]
  apply (ae_map_iff hf.measurable.aemeasurable
    (measurableSet_eq_fun (hg.comp hB) (hA.measurable.comp hg))).mpr
  filter_upwards [hl, hA.quasiMeasurePreserving.ae hl] with x hx hx'
  change g (B (f x)) = A (g (f x))
  rw [← h x, hx', hx]

theorem productErgodic_of_aeInverse {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq X] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : X → X} {B : Y → Y} {f : X → Y} {g : Y → X}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hA : MeasurePreserving A μ μ) (hB : Measurable B)
    (h : Semiconj f A B) (hl : ∀ᵐ x ∂μ, g (f x) = x)
    (hErg : Ergodic (Prod.map B B) (ν.prod ν)) :
    Ergodic (Prod.map A A) (μ.prod μ) := by
  refine ⟨hA.prod hA, preErgodic_aeSemiconj (hg.prod hg) hErg.toPreErgodic ?_⟩
  have H := inverse_aeSemiconj hf hg.measurable hA hB h hl
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae H,
    measurePreserving_snd.quasiMeasurePreserving.ae H] with z hz₁ hz₂
  exact Prod.ext hz₁ hz₂

#print axioms productErgodic_of_aeInverse
end ToralAbC.Nested.Descent.Shift.Paired.Native
