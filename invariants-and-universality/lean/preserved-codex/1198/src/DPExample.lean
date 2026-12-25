import DPHaydon
import PrintedDalesPlebanekCompactDual

/-! §11.9.8, lines 19–30. The data actually used from Dales–Plebanek,
Example 3.5, with the support condition stated just for probability laws. -/

open MeasureTheory Set Function Filter Topology TopologicalSpace Cardinal
open InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal
namespace DP45

variable {H : Type} [TopologicalSpace H] [T2Space H] {B : Set (Set H)}

/-- A first-countable Hausdorff space with a basis of size at most continuum
has at most continuum many points. Apply this to the cited compactum. -/
theorem first_countable_bound [FirstCountableTopology H]
    (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠) : #H ≤ 𝔠 := by
  classical
  let J := {u : Set H | u ∈ B ∧ u.Nonempty}
  let f : J → H := fun u => u.2.2.choose
  have hd : DenseRange f := by
    apply dense_iff_inter_open.mpr
    rintro U ho ⟨x, hx⟩
    obtain ⟨V, hv, hxv, hvU⟩ := hB.exists_subset_of_mem_open hx ho
    let i : J := ⟨V, hv, x, hxv⟩
    exact ⟨f i, hvU i.2.2.choose_spec, mem_range_self i⟩
  have seq (x : H) : ∃ u : ℕ → J, Tendsto (f ∘ u) atTop (𝓝 x) := by
    obtain ⟨v, hv, lim⟩ := mem_closure_iff_seq_limit.mp (hd x)
    choose u hu using hv
    refine ⟨u, ?_⟩
    rwa [show f ∘ u = v from funext hu]
  choose u hu using seq
  have hinj : Injective u := by
    intro x y e
    have h := hu x
    rw [e] at h
    exact tendsto_nhds_unique h (hu y)
  have hj : #J ≤ 𝔠 := (mk_le_mk_of_subset (show J ⊆ B from fun _ h => h.1)).trans hw
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right hj).trans_eq continuum_power_aleph0

variable [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

omit [CompactSpace H] [BorelSpace H] in
/-- Pass from singular probabilities to finite singular parts. -/
theorem singular_support_finite (μ : Measure H)
    (hs : ∀ ν : Measure H, IsProbabilityMeasure ν → ν.Regular → ν ⟂ₘ μ →
      MetrizableSpace ν.support)
    (ν : Measure H) (hf : IsFiniteMeasure ν) (hr : ν.Regular) (h : ν ⟂ₘ μ) :
    MetrizableSpace ν.support := by
  by_cases hz : ν = 0
  · rw [hz, Measure.support_zero]
    infer_instance
  let c := (ν univ)⁻¹
  have h0 : ν univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hz
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)
  have hp : IsProbabilityMeasure (c • ν) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)⟩
  have hr' : (c • ν).Regular := Measure.Regular.smul (ENNReal.inv_ne_top.mpr h0)
  have ha : ν ≪ c • ν := by
    intro A he
    rw [Measure.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  have heq : ν.support = (c • ν).support :=
    Subset.antisymm ha.support_mono Measure.smul_absolutelyContinuous.support_mono
  rw [heq]
  exact hs _ hp hr' (h.smul c)

/-- The exact number of Radon probabilities on H. -/
theorem haydon_radon_card (hH : #H = 𝔠) (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.Regular]
    (hs : ∀ ν : Measure H, IsProbabilityMeasure ν → ν.Regular → ν ⟂ₘ μ →
      MetrizableSpace ν.support) :
    #{ν : Measure H // IsProbabilityMeasure ν ∧ ν.Regular} = 𝔠 := by
  refine le_antisymm (haydon_radon_le hH hB hw μ (singular_support_finite μ hs)) ?_
  let F : H → {ν : Measure H // IsProbabilityMeasure ν ∧ ν.Regular} :=
    fun x => ⟨Measure.dirac x, inferInstance, compactDual_dirac_regular H x⟩
  have hi : Injective F := fun _ _ e => injective_dirac (congrArg Subtype.val e)
  exact hH.symm.trans_le (mk_le_of_injective hi)

#print axioms first_countable_bound
#print axioms singular_support_finite
#print axioms haydon_radon_card
end DP45
