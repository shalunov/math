import IU991Base
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Theorem 9.9.1, Source/InvariantChoice.tex 2467–2484.
Normalize on the matching event where possible. Both pushforwards of
this same restricted law contribute to the average. -/

namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory Filter HomogeneousHost.Scott
open scoped ENNReal Classical
noncomputable section
variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

def normalizer (ρ : Measure Z) : ℝ≥0∞ := if ρ univ = 0 then 1 else (ρ univ)⁻¹

theorem normalizer_ne_zero (ρ : Measure Z) [IsFiniteMeasure ρ] : normalizer ρ ≠ 0 := by
  unfold normalizer
  split
  · exact one_ne_zero
  · exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

def normalized (ρ : Measure Z) := normalizer ρ • ρ

theorem normalized_univ (ρ : Measure Z) [IsFiniteMeasure ρ] (h : ρ univ ≠ 0) :
    normalized ρ univ = 1 := by
  simp only [normalized,normalizer,ite_eq_right h,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

instance normalized_finite (ρ : Measure Z) [IsFiniteMeasure ρ] : IsFiniteMeasure (normalized ρ) where
  measure_univ_lt_top := by
    by_cases h : ρ univ = 0
    · simp [normalized,Measure.smul_apply,h]
    · rw [normalized_univ ρ h]
      exact ENNReal.one_lt_top

theorem ae_normalized (ρ : Measure Z) [IsFiniteMeasure ρ] {P : Z → Prop} :
    (∀ᵐ z ∂normalized ρ, P z) ↔ ∀ᵐ z ∂ρ, P z :=
  Measure.ae_ennreal_smul_measure_iff (normalizer_ne_zero ρ)

def average (ρ : Measure Z) (F G : Z → Diagram) : Measure Diagram :=
  (2 : ℝ≥0∞)⁻¹ • ((normalized ρ).map F + (normalized ρ).map G)

instance average_finite (ρ : Measure Z) [IsFiniteMeasure ρ] (F G : Z → Diagram) :
    IsFiniteMeasure (average ρ F G) where
  measure_univ_lt_top := by
    rw [average,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

theorem ae_average (ρ : Measure Z) [IsFiniteMeasure ρ] {F G : Z → Diagram}
    (hf : Measurable F) (hg : Measurable G) {P : Diagram → Prop}
    (hp : MeasurableSet {M | P M}) :
    (∀ᵐ M ∂average ρ F G, P M) ↔
      (∀ᵐ z ∂ρ, P (F z)) ∧ (∀ᵐ z ∂ρ, P (G z)) := by
  rw [average,Measure.ae_ennreal_smul_measure_iff (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0),
    ae_add_measure_iff,ae_map_iff hf.aemeasurable hp,ae_map_iff hg.aemeasurable hp,
    ae_normalized,ae_normalized]

theorem ae_left_average (ρ : Measure Z) [IsFiniteMeasure ρ] {F G : Z → Diagram}
    (hf : Measurable F) {P : Diagram → Prop} (h : ∀ᵐ M ∂average ρ F G, P M) :
    ∀ᵐ z ∂ρ, P (F z) := by
  rw [average,Measure.ae_ennreal_smul_measure_iff (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0),
    ae_add_measure_iff] at h
  exact (ae_normalized ρ).mp (ae_of_ae_map hf.aemeasurable h.1)


def ListedLabels (π : Measure (X × Y)) (A : X → Diagram) (B : Y → Diagram) : Prop :=
  ∀ (f : Y → ℝ) (g : Word → X → ℝ), Measurable f → (∀ v, Measurable (g v)) →
    (∀ p ∈ matchSet A B, ∃ v, g v p.1 = f p.2) →
      ∃ S : Set ℝ, S.Countable ∧ ∀ᵐ p ∂π.restrict (matchSet A B), f p.2 ∈ S

theorem law_of_listed {π : Measure (X × Y)} [IsFiniteMeasure π]
    {A : X → Diagram} {B : Y → Diagram} (ha : Measurable A) (hb : Measurable B)
    (hm : NullMeasurableSet (matchSet A B) π) (hl : ListedLabels π A B) :
    CountableOrbitLaw (average (π.restrict (matchSet A B)) (A ∘ Prod.fst) (B ∘ Prod.snd)) := by
  intro f hf hi
  have one (u : Word) :
      ∃ S : Set ℝ, S.Countable ∧ ∀ᵐ p ∂π.restrict (matchSet A B), f (B p.2) u ∈ S := by
    refine hl (fun y => f (B y) u) (fun v x => f (A x) v)
      ((hf u).comp hb) (fun v => (hf v).comp ha) ?_
    intro p hp
    obtain ⟨v,hv⟩ := hi _ _ (iso_symm hp) u
    exact ⟨v,hv.symm⟩
  choose S hs hv using one
  have hS : (⋃ u, S u).Countable := countable_iUnion hs
  refine ⟨_,hS,(ae_average _ (ha.comp measurable_fst) (hb.comp measurable_snd)
    (P := fun M => ∀ u, f M u ∈ ⋃ i, S i) (allB fun u =>
      hS.measurableSet.preimage (hf u))).mpr ?_⟩
  constructor
  · filter_upwards [ae_restrict_mem₀ hm,ae_all_iff.mpr hv] with p hp h u
    obtain ⟨v,he⟩ := hi _ _ hp u
    exact mem_iUnion.mpr ⟨v,he.symm ▸ h v⟩
  · filter_upwards [ae_all_iff.mpr hv] with p h u
    exact mem_iUnion.mpr ⟨u,h u⟩

#print axioms law_of_listed
#print axioms ae_left_average
end
end InvariantsUniversality.StructuralCollision
