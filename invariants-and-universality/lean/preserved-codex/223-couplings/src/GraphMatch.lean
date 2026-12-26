import GraphChart
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Sub

open MeasureTheory Filter Set

namespace RNC

variable {X : Type} [MeasurableSpace X]

/-- Take the smaller of the two densities against the sum measure. On the measurable
side where the first density is smaller, this removes all the first mass. On the
complementary side it removes all the second mass. -/
theorem common_part (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ β : Measure X, β ≤ μ ∧ β ≤ ν ∧
      ∃ T : Set X, MeasurableSet T ∧ β T = μ T ∧ β Tᶜ = ν Tᶜ := by
  let w := μ + ν
  let p := μ.rnDeriv w
  let q := ν.rnDeriv w
  let T := {x | p x ≤ q x}
  have hT : MeasurableSet T :=
    measurableSet_le (Measure.measurable_rnDeriv μ w) (Measure.measurable_rnDeriv ν w)
  have hμ : μ ≪ w := (show μ ≤ w from Measure.le_add_right le_rfl).absolutelyContinuous
  have hν : ν ≪ w := (show ν ≤ w from Measure.le_add_left le_rfl).absolutelyContinuous
  refine ⟨w.withDensity (fun x => min (p x) (q x)), ?_, ?_, T, hT, ?_, ?_⟩
  · refine le_trans ?_ (Measure.withDensity_rnDeriv_le μ w)
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  · refine le_trans ?_ (Measure.withDensity_rnDeriv_le ν w)
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
  · rw [withDensity_apply _ hT]
    exact (setLIntegral_congr_fun hT (fun _ hx => min_eq_left hx)).trans
      (Measure.setLIntegral_rnDeriv' hμ hT)
  · rw [withDensity_apply _ hT.compl]
    exact (setLIntegral_congr_fun hT.compl (fun _ hx => min_eq_right (le_of_not_ge hx))).trans
      (Measure.setLIntegral_rnDeriv' hν hT.compl)

/-- Any submeasure of the image of the restricted measure can be pulled back along
the inverse chart. The proof uses measurable tests, so no measurable diagonal is needed. -/
theorem Chart.pullback (c : Chart X) {μ β : Measure X} (hβ : β ≤ (μ.restrict c.s).map c.f) :
    β.map c.g ≤ μ.restrict c.s ∧ (β.map c.g).map c.f = β := by
  constructor
  · refine (Measure.map_mono hβ c.hg).trans_eq ?_
    rw [Measure.map_map c.hg c.hf]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact (ae_restrict_mem c.hs).mono fun x hx => c.inv x hx
  · rw [Measure.map_map c.hf c.hg]
    refine Measure.ext fun t ht => ?_
    rw [Measure.map_apply (c.hf.comp c.hg) ht]
    apply measure_congr
    have he : ∀ᵐ y ∂(μ.restrict c.s).map c.f, c.f (c.g y) ∈ t ↔ y ∈ t := by
      refine (ae_map_iff c.hf.aemeasurable ?_).mpr ?_
      · exact MeasurableSet.iff ((c.hf.comp c.hg) ht) ht
      · filter_upwards [ae_restrict_mem c.hs] with x hx
        rw [c.inv x hx]
    exact (he.filter_mono (ae_mono hβ)).mono fun _ h => propext h

/-- Match two finite residual measures across one partial bijection.
The first residual is concentrated on a measurable set whose image in this
chart has zero second residual mass. -/
theorem match_chart (c : Chart X) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ α : Measure X, α ≤ μ ∧ α c.sᶜ = 0 ∧ α.map c.f ≤ ν ∧
      ∃ S : Set X, MeasurableSet S ∧ (μ - α) Sᶜ = 0 ∧ (ν - α.map c.f) (c.f '' (S ∩ c.s)) = 0 := by
  obtain ⟨β, hb, hbν, T, hT, he, he'⟩ := common_part ((μ.restrict c.s).map c.f) ν
  obtain ⟨ha, heq⟩ := c.pullback hb
  let α := β.map c.g
  have haμ : α ≤ μ := ha.trans Measure.restrict_le_self
  have hzero : α c.sᶜ = 0 := by
    exact (ae_restrict_mem c.hs).filter_mono (ae_mono ha)
  have : IsFiniteMeasure α := isFiniteMeasure_of_le μ haμ
  have : IsFiniteMeasure β := isFiniteMeasure_of_le ν hbν
  let U := c.f ⁻¹' T ∩ c.s
  have hU : MeasurableSet U := (c.hf hT).inter c.hs
  refine ⟨α, haμ, hzero, heq.le.trans hbν, Uᶜ, hU.compl, ?_, ?_⟩
  · have hmass : α U = μ U := calc
      α U = α (c.f ⁻¹' T) := measure_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr hzero))
      _ = α.map c.f T := (Measure.map_apply c.hf hT).symm
      _ = β T := by rw [show α.map c.f = β from heq]
      _ = μ U := by rw [he, Measure.map_apply c.hf hT, Measure.restrict_apply (c.hf hT)]
    rw [compl_compl, Measure.sub_apply hU haμ, hmass, tsub_self]
  · rw [show α.map c.f = β from heq]
    refine measure_mono_null ?_ (show (ν - β) Tᶜ = 0 by
      rw [Measure.sub_apply hT.compl hbν, he', tsub_self])
    rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩ hxt
    exact hx ⟨hxt, hs⟩

end RNC
