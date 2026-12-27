import DGNativeSameMarginal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Decoration
open Filter MeasureTheory
noncomputable section
variable [MeasurableSpace Letter] [BorelSpace Letter]

structure Reversal (μ : Measure (Tape Letter)) where
  fwd : Tape Letter → Tape Letter
  inv : Tape Letter → Tape Letter
  to_pres : MeasurePreserving fwd μ μ
  inv_pres : MeasurePreserving inv μ μ
  left : ∀ᵐ x ∂μ, inv (fwd x) = x
  right : ∀ᵐ x ∂μ, fwd (inv x) = x
  intertwines : ∀ᵐ x ∂μ, fwd (step x) = back (fwd x)

theorem reversal_of_graph (η : Measure TapePair) (μ : Measure (Tape Letter))
    (h₁ : η.map Prod.fst = μ) (h₂ : η.map Prod.snd = μ)
    (hstat : MeasurePreserving counterShift η η)
    (R Q : Tape Letter → Tape Letter) (hR : Measurable R) (hQ : Measurable Q)
    (hRgraph : ∀ᵐ p ∂η, R p.1 = p.2)
    (hQgraph : ∀ᵐ p ∂η, Q p.2 = p.1) : Nonempty (Reversal μ) := by
  have hRP : MeasurePreserving R μ μ := by
    refine ⟨hR,?_⟩
    rw [← h₁,Measure.map_map hR measurable_fst]
    exact (Measure.map_congr hRgraph).trans (h₂.trans h₁.symm)
  have hQP : MeasurePreserving Q μ μ := by
    refine ⟨hQ,?_⟩
    rw [← h₂,Measure.map_map hQ measurable_snd]
    exact (Measure.map_congr hQgraph).trans (h₁.trans h₂.symm)
  refine ⟨⟨R,Q,hRP,hQP,?_,?_,?_⟩⟩
  · rw [← h₁]
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hQ.comp hR) measurable_id)).mpr
    filter_upwards [hRgraph,hQgraph] with p hr hq
    exact (congrArg Q hr).trans hq
  · rw [← h₂]
    apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hR.comp hQ) measurable_id)).mpr
    filter_upwards [hRgraph,hQgraph] with p hr hq
    exact (congrArg R hq).trans hr
  · rw [← h₁]
    apply (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hR.comp step_continuous.measurable)
        (back_continuous.measurable.comp hR))).mpr
    filter_upwards [hRgraph,hstat.quasiMeasurePreserving.ae hRgraph] with p hr hstep
    change R (step p.1) = back p.2 at hstep
    exact hstep.trans (congrArg back hr.symm)
theorem reversal_of_coordinate_graph (η : Measure TapePair) (μ : Measure (Tape Letter))
    (h₁ : η.map Prod.fst = μ) (h₂ : η.map Prod.snd = μ)
    (hstat : MeasurePreserving counterShift η η)
    (hF : ∀ i : ℤ, ∃ f : Tape Letter → Letter, Measurable f ∧
      (∀ᵐ p ∂η, f p.1 = p.2 i))
    (hG : ∀ i : ℤ, ∃ f : Tape Letter → Letter, Measurable f ∧
      (∀ᵐ p ∂η, f p.2 = p.1 i)) : Nonempty (Reversal μ) := by
  choose F hFm hFe using hF
  choose G hGm hGe using hG
  let R (x : Tape Letter) : Tape Letter := fun i => F i x
  let Q (x : Tape Letter) : Tape Letter := fun i => G i x
  have hRm : Measurable R := Measurable.of_eval hFm
  have hQm : Measurable Q := Measurable.of_eval hGm
  have hRe : ∀ᵐ p ∂η, R p.1 = p.2 := by
    filter_upwards [ae_all_iff.mpr hFe] with p hp
    exact funext hp
  have hQe : ∀ᵐ p ∂η, Q p.2 = p.1 := by
    filter_upwards [ae_all_iff.mpr hGe] with p hp
    exact funext hp
  exact reversal_of_graph η μ h₁ h₂ hstat R Q hRm hQm hRe hQe
end
end ToralAbC.Nested.Descent.Shift.Paired
