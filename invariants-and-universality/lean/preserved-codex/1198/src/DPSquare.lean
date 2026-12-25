import DPExample
import DPInterval
import DPWeight
import DPUncountable

/-! Invariants and Universality §11.9.8, new:atom:dp45, lines 19–75.

The input H is the compactum cited in Dales–Plebanek Example 3.5.
The statements here do not assert the existence of that input.
The square always uses its topological Borel sigma-algebra. -/

open MeasureTheory Set Function TopologicalSpace Cardinal
open InvariantsAndUniversality.MeasureGeometry
namespace DP45

variable {H : Type} [TopologicalSpace H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] {B : Set (Set H)}

/-- Both actual Radon multiplicities on the square of the cited compactum.
Only CH is needed for this calculation. -/
theorem haydon_square [MeasurableSpace (H × H)] [BorelSpace (H × H)]
    (hCH : Cardinal.continuum.{0} = ℵ₁) (hH : #H = 𝔠)
    (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.Regular] (ht : ℵ₀ < absoluteMeasuredType μ)
    (hs : ∀ ν : Measure H, IsProbabilityMeasure ν → ν.Regular → ν ⟂ₘ μ →
      MetrizableSpace ν.support) :
    #(H × H) = 𝔠 ∧ absoluteRadonMaharamMultiplicity (H × H) ℵ₀ = 𝔠 ∧
      absoluteRadonMaharamMultiplicity (H × H) ℵ₁ = 2 ^ 𝔠 := by
  have hc := haydon_radon_card hH hB hw μ hs
  obtain ⟨ν, hp, hr, hh, hn⟩ := homogeneous_component hCH hB hw μ ht
  obtain ⟨f, hf⟩ := interval_surjection_of_radon ν
  refine ⟨?_, countable_multiplicity hc.le f hf, uncountable_multiplicity hCH hB hw ν hh⟩
  rw [mk_prod, lift_id, hH, continuum_mul_self]

/-- §11.9.8 starting at the invocation of Example 3.5. The point count of H
follows from first countability and the interval surjection. The second
cardinal hypothesis is retained as printed, though unused after choosing H. -/
theorem dales_plebanek_of_example [FirstCountableTopology H]
    (hCH : Cardinal.continuum.{0} = ℵ₁) (_hG : (2 : Cardinal.{0}) ^ 𝔠 = ℵ_ 2)
    (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.Regular] (ht : ℵ₀ < absoluteMeasuredType μ)
    (hs : ∀ ν : Measure H, IsProbabilityMeasure ν → ν.Regular → ν ⟂ₘ μ →
      MetrizableSpace ν.support) :
    ∃ (K : Type) (t : TopologicalSpace K), CompactSpace K ∧ T2Space K ∧ #K = 𝔠 ∧
      @absoluteRadonMaharamMultiplicity K (borel K) t ℵ₀ = 𝔠 ∧
      @absoluteRadonMaharamMultiplicity K (borel K) t ℵ₁ = 2 ^ 𝔠 := by
  obtain ⟨ν, hp, hr, _, hn⟩ := homogeneous_component hCH hB hw μ ht
  obtain ⟨f, hf⟩ := interval_surjection_of_radon ν
  have hH := le_antisymm (first_countable_bound hB hw)
    (mk_unitInterval.symm.trans_le (mk_le_of_surjective hf))
  let : MeasurableSpace (H × H) := borel (H × H)
  have : BorelSpace (H × H) := ⟨rfl⟩
  obtain ⟨hK, h0, h1⟩ := haydon_square hCH hH hB hw μ ht hs
  exact ⟨H × H, inferInstance, inferInstance, inferInstance, hK, h0, h1⟩

#print axioms haydon_square
#print axioms dales_plebanek_of_example
end DP45
