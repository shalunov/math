import DPAction
import DPBits
import DPJoin
import DPTrace
import DPTests
import DPCountable

/-! §11.9.8, lines 49–75. Realize each transported translation as a Radon
joining. Use the public event-trace theorem to transfer homogeneous type. -/

open MeasureTheory Set Function Filter Cardinal TopologicalSpace
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
namespace DP45

variable {H : Type} [TopologicalSpace H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [m₂ : MeasurableSpace (H × H)] [BorelSpace (H × H)]

/-- The rectangle identities give both the full event trace and the bit identities.
The same bit functions on H work simultaneously for the whole family. -/
theorem homogeneous_joinings (μ : Measure H) [IsProbabilityMeasure μ] [μ.Regular]
    (hμ : AbsoluteHomogeneousLaw μ ℵ₁) :
    ∃ b : BitIndex → H → Bool, (∀ i, Measurable (b i)) ∧
      ∀ t : BitIndex → Bool, ∃ Λ ∈ absoluteHomogeneousRadonClass (H × H) ℵ₁,
        Λ.map Prod.fst = μ ∧ Λ.map Prod.snd = μ ∧
        ∀ i, ∀ᵐ p ∂Λ, b i p.2 = (b i p.1 ^^ t i) := by
  obtain ⟨b, hb, hall⟩ := translated_actions μ hμ
  refine ⟨b, hb, fun t => ?_⟩
  obtain ⟨T, hT, hp, hi, hbit⟩ := hall t
  obtain ⟨Λ, hprob, hreg, hf, hs, hrect⟩ :=
    exists_radon_joining (m₂ := m₂) μ T hT hp hi
  have hr (A : Set H) (ha : MeasurableSet A) (B : Set H) (hb' : MeasurableSet B) :
      Λ.real (A ×ˢ B) = ∫ y in B, (T A).indicator (fun _ => (1 : ℝ)) y ∂μ := by
    rw [setIntegral_indicator (hT A ha), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hrect _ _ ha hb']
    rfl
  have htr : EventTrace Prod.snd Λ := by
    apply joining_eventTrace hf hs
    intro A ha
    exact ⟨T A, hT A ha, joining_indicator_ae hs ha (hT A ha) EventuallyEq.rfl (hr A ha)⟩
  refine ⟨Λ, ⟨hprob, hreg, ?_⟩, hf, hs, fun i => ?_⟩
  · apply (absoluteHomogeneousLaw_map_iff_of_eventTrace continuous_snd.measurable Λ htr).mp
    rwa [hs]
  · have ha : MeasurableSet {x | b i x = true} := measurableSet_eq.preimage (hb i)
    refine joining_coordinate_ae hs (hb i) (t i) ?_ (hr _ ha)
    filter_upwards [hbit i] with x hx
    simp only [indicator, hx, mem_ofPred_eq]

#print axioms homogeneous_joinings

/-- All translations give pairwise singular homogeneous laws, and the tests
on the compact square give the matching upper bound. -/
theorem uncountable_multiplicity {B : Set (Set H)} (hCH : Cardinal.continuum.{0} = ℵ₁)
    (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.Regular]
    (hμ : AbsoluteHomogeneousLaw μ ℵ₁) :
    absoluteRadonMaharamMultiplicity (H × H) ℵ₁ = 2 ^ 𝔠 := by
  obtain ⟨b, hb, hall⟩ := homogeneous_joinings (m₂ := m₂) μ hμ
  choose Λ hΛ hf hs hbit using hall
  obtain ⟨hsep, hcard⟩ := translated_joinings_singular_card hCH mk_bitIndex b hb Λ
    (fun t => (hΛ t).1) hbit
  refine multiplicity_eq_of_bounds (aleph0_lt_continuum.trans (cantor 𝔠))
    ?_ ⟨?_, hsep⟩ hcard
  · refine le_trans ?_ (square_radon_tests_le hB hw)
    exact mk_subtype_le_of_subset fun _ h => ⟨h.1, h.2.1⟩
  · rintro _ ⟨t, rfl⟩
    exact hΛ t

#print axioms uncountable_multiplicity
end DP45
