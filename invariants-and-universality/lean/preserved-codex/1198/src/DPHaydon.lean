import DPSupport
import DPTests
import MeasureGeometry

/-! §11.9.8, lines 22–30. The upper bound on the number of laws on Haydon's H. -/
open TopologicalSpace MeasureTheory Set Function Filter Cardinal
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureGeometry
namespace DP45

variable {H : Type} [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {B : Set (Set H)}

/-- Encode a Radon law by the real L¹ density of its absolutely continuous part
and its singular part. The support hypothesis is the property of the distinguished
law in the cited Haydon example. -/
theorem haydon_radon_le (hH : #H = 𝔠) (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.Regular]
    (hs : ∀ ν : Measure H, IsFiniteMeasure ν → ν.Regular → ν ⟂ₘ μ →
      MetrizableSpace ν.support) :
    #{ν : Measure H // IsProbabilityMeasure ν ∧ ν.Regular} ≤ 𝔠 := by
  let P := {ν : Measure H // IsProbabilityMeasure ν ∧ ν.Regular}
  let S := {ν : Measure H // IsFiniteMeasure ν ∧ ν.Regular ∧ MetrizableSpace ν.support}
  have intg (ν : P) : Integrable (fun x => (ν.1.rnDeriv μ x).toReal) μ := by
    have := ν.2.1
    exact Measure.integrable_toReal_rnDeriv
  let dens : P → Lp ℝ 1 μ := fun ν => (intg ν).toL1 _
  have hd (ν : P) : (fun x => ENNReal.ofReal (dens ν x)) =ᵐ[μ] ν.1.rnDeriv μ := by
    have := ν.2.1
    filter_upwards [(intg ν).coeFn_toL1, ν.1.rnDeriv_lt_top μ] with x hx ht
    exact (congrArg ENNReal.ofReal hx).trans (ENNReal.ofReal_toReal ht.ne)
  let sing : P → S := fun ν => by
    have := ν.2.1
    have := ν.2.2
    have hr := regular_of_le_finite_regular (ν.1.singularPart_le μ)
    have hf := isFiniteMeasure_of_le ν.1 (ν.1.singularPart_le μ)
    exact ⟨ν.1.singularPart μ, hf, hr, hs _ hf hr (ν.1.mutuallySingular_singularPart μ)⟩
  have hrec (ν : P) : ν.1 = (sing ν).1 + μ.withDensity (fun x => ENNReal.ofReal (dens ν x)) := by
    have := ν.2.1
    rw [withDensity_congr_ae (hd ν)]
    exact ν.1.haveLebesgueDecomposition_add μ
  have hinj : Injective (fun ν : P => (dens ν, sing ν)) := by
    intro ν ρ h
    obtain ⟨hd', hs'⟩ := Prod.mk.inj h
    apply Subtype.ext
    rw [hrec ν, hrec ρ, hd', hs']
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' (l1_densities_le hB hw μ) (mk_regular_metrizable_support_le hH)).trans_eq
    continuum_mul_self

#print axioms haydon_radon_le
end DP45
