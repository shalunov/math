import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

open Set MeasureTheory Filter

namespace RNC

/-- Product of coordinatewise couplings. The two projections have the required
raw product laws. Countability gives a single conull set where every coordinate
is related, so the test event need only be measurable in the two completions. -/
theorem product_coupling {J X : Type*} [Countable J] [MeasurableSpace X]
    (R : X → X → Prop) (μ ν : J → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (couple : ∀ i, ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ i ∧ γ.map Prod.snd = ν i ∧ (∀ᵐ z ∂γ, R z.1 z.2))
    (A : Set (J → X)) (hμ : NullMeasurableSet A (Measure.infinitePi μ))
    (hν : NullMeasurableSet A (Measure.infinitePi ν))
    (hinv : ∀ x y, (∀ i, R (x i) (y i)) → (x ∈ A ↔ y ∈ A)) :
    Measure.infinitePi μ A = Measure.infinitePi ν A := by
  choose γ hγ h₁ h₂ hR using couple
  let : ∀ i, IsProbabilityMeasure (γ i) := hγ
  have hfst : MeasurePreserving (fun (z : J → X × X) i => (z i).1)
      (Measure.infinitePi γ) (Measure.infinitePi μ) := by
    refine ⟨measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.infinitePi_map_pi γ (f := fun _ => Prod.fst) (fun _ => measurable_fst),
      funext h₁]
  have hsnd : MeasurePreserving (fun (z : J → X × X) i => (z i).2)
      (Measure.infinitePi γ) (Measure.infinitePi ν) := by
    refine ⟨measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.infinitePi_map_pi γ (f := fun _ => Prod.snd) (fun _ => measurable_snd),
      funext h₂]
  have hgood : ∀ᵐ z ∂Measure.infinitePi γ, ∀ i, R (z i).1 (z i).2 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval_infinitePi γ i).quasiMeasurePreserving.ae (hR i)
  rw [← hfst.measure_preimage hμ, ← hsnd.measure_preimage hν]
  apply measure_congr
  filter_upwards [hgood] with z hz
  exact propext (hinv (fun i => (z i).1) (fun i => (z i).2) hz)

/-- Pull universal null measurability on tapes back along a measurable
injection. There is no measurability requirement on the image set. -/
theorem nullMeasurable_of_tapes
    (h : ∀ ρ : Measure (ℕ → Bool), IsFiniteMeasure ρ →
      ∀ A : Set (ℕ → Bool), NullMeasurableSet A ρ)
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) : NullMeasurableSet A μ := by
  obtain ⟨f, hf, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hmap : MeasurePreserving f μ (μ.map f) := ⟨hf, rfl⟩
  have hA := (h (μ.map f) inferInstance (f '' A)).preimage hmap.quasiMeasurePreserving
  rwa [Set.preimage_image_eq _ hi] at hA

/-- Saturation identifies the test set as the pullback of its quotient image. -/
theorem saturated_agreement {X D : Type*} [MeasurableSpace X] (q : X → D)
    (R : X → X → Prop) (hR : ∀ x y, q x = q y → R x y)
    (μ ν : Measure X) (he : ∀ A : Set D, μ (q ⁻¹' A) = ν (q ⁻¹' A))
    (S : Set X) (hs : ∀ x y, R x y → (x ∈ S ↔ y ∈ S)) : μ S = ν S := by
  have hpre : q ⁻¹' (q '' S) = S := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      exact (hs y x (hR y x e)).mp hy
    · exact fun hx => ⟨x, hx, rfl⟩
  simpa only [hpre] using he (q '' S)

end RNC

#print axioms RNC.product_coupling
#print axioms RNC.nullMeasurable_of_tapes
#print axioms RNC.saturated_agreement
