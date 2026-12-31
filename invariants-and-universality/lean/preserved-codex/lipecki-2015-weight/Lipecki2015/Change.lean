import Lipecki2015.Weight
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {b : X → ℝ≥0∞} {p : S → X}

/-- An equivalent change of base law. Finiteness of the two laws is imposed where used. -/
structure Change (μ ν : Measure X) (b : X → ℝ≥0∞) : Prop where
  measurable : Measurable b
  pos : ∀ᵐ x ∂μ, b x ≠ 0
  finite : ∀ᵐ x ∂μ, b x ≠ ∞
  law : μ.withDensity b = ν

namespace Change
variable (h : Change μ ν b)
include h

theorem symm : Change ν μ b⁻¹ := by
  have ac : ν ≪ μ := h.law ▸ withDensity_absolutelyContinuous μ b
  refine ⟨h.measurable.inv,?_,?_,?_⟩
  · filter_upwards [ac.ae_le h.finite] with x e
    exact ENNReal.inv_ne_zero.mpr e
  · filter_upwards [ac.ae_le h.pos] with x e
    exact ENNReal.inv_ne_top.mpr e
  · rw [← h.law]
    exact withDensity_inv_same₀ h.measurable.aemeasurable h.pos h.finite

theorem ac : ν ≪ μ := h.law ▸ withDensity_absolutelyContinuous μ b

theorem equiv (E : Set X) : 0 < μ E ↔ 0 < ν E := by
  simp only [pos_iff_ne_zero]
  exact ⟨mt (fun e => h.symm.ac e),mt (fun e => h.ac e)⟩

theorem int [IsFiniteMeasure ν] : (∫⁻ x, b x ∂μ) ≠ ∞ := by
  have q := measure_ne_top ν univ
  rwa [← h.law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at q

theorem lift (hp : Measurable p) {v : Measure S} (m : v.map p = μ) :
    Change v (v.withDensity (b ∘ p)) (b ∘ p) :=
  ⟨h.measurable.comp hp,ae_of_ae_map hp.aemeasurable (m.symm ▸ h.pos),
    ae_of_ae_map hp.aemeasurable (m.symm ▸ h.finite),rfl⟩

theorem marginal (hp : Measurable p) {v : Measure S} (m : v.map p = μ) :
    (v.withDensity (b ∘ p)).map p = ν := by
  rw [map_withDensity_pullback _ hp h.measurable,m,h.law]

theorem undo (hp : Measurable p) {v : Measure S} (m : v.map p = μ) :
    (v.withDensity (b ∘ p)).withDensity (b⁻¹ ∘ p) = v := (h.lift hp m).symm.law

theorem image_finite [IsFiniteMeasure ν] (hp : Measurable p) {v : Measure S} (m : v.map p = μ) :
    IsFiniteMeasure (v.withDensity (b ∘ p)) :=
  measure_solidHull_finite hp (h.marginal hp m).le

variable {Z : Type*} {P : Y → Measure S} {Q : Z → Measure S}
    (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (e : Y ≃ Z) (w : ∀ i, Q (e i) = (P i).withDensity (b ∘ p))

include hp m w in
theorem rank_forward {A : Set (Set S)} {B : Set X} {n : ℕ} (r : RankObservedOn P p μ A B n) :
    RankObservedOn Q p ν A B n := by
  obtain ⟨D,d,md,pos,C,c,dis,t⟩ := r
  refine ⟨D,d,md,(h.equiv D).mp pos,C,c,dis,fun j => ?_⟩
  obtain ⟨ρ,⟨g,mρ⟩,z⟩ := t j
  refine ⟨ρ.withDensity (b ∘ p),⟨?_,?_⟩,withDensity_absolutelyContinuous _ _ z⟩
  · apply (g.of_generators (H := Q) ?_).trans_ac (withDensity_absolutelyContinuous _ _)
    intro i
    apply (CountablyGeneratedAC.generator Q (e i)).trans_ac
    rw [w i]
    exact (h.lift hp (m i)).symm.ac
  · rw [map_withDensity_pullback _ hp h.measurable,mρ,← restrict_withDensity md,h.law]

include hp m w in
theorem rank_iff (A : Set (Set S)) (n : ℕ) (R : Set X) :
    ObservationRankLevel P p μ A n R ↔ ObservationRankLevel Q p ν A n R := by
  have mq : ∀ j, (Q j).map p = ν := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [w i]
    exact h.marginal hp (m i)
  have inv : ∀ j, P (e.symm j) = (Q j).withDensity (b⁻¹ ∘ p) := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [e.symm_apply_apply,w i,h.undo hp (m i)]
  constructor
  · rintro ⟨r,z⟩
    refine ⟨r,fun B d => ?_⟩
    rw [← h.equiv (B ∩ R),z B d]
    exact ⟨h.rank_forward hp m e w,h.symm.rank_forward hp mq e.symm inv⟩
  · rintro ⟨r,z⟩
    refine ⟨r,fun B d => ?_⟩
    rw [h.equiv (B ∩ R),z B d]
    exact ⟨h.symm.rank_forward hp mq e.symm inv,h.rank_forward hp m e w⟩
end Change
end Lipecki2015
