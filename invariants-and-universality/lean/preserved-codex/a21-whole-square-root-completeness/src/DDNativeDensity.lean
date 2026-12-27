import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Real

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open MeasureTheory Set
open scoped ENNReal symmDiff

theorem cylinder_density {ι : Type} {A : ι → Type} [∀ i, MeasurableSpace (A i)]
    {μ : Measure (∀ i, A i)} [IsFiniteMeasure μ] {s : Set (∀ i, A i)}
    (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ measurableCylinders A, μ.real (t ∆ s) < ε := by
  have hcover : ∃ D : Set (Set (∀ i, A i)), D.Countable ∧
      D ⊆ measurableCylinders A ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro t ht
    have h : t = Set.univ := ht
    rw [h]
    exact univ_mem_measurableCylinders A
  obtain ⟨t,ht,hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (isSetRing_measurableCylinders (α:=A)) hcover generateFrom_measurableCylinders.symm hs
    (ENNReal.ofReal_pos.mpr hε)
  refine ⟨t,ht,?_⟩
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (ENNReal.ofReal_ne_top)).mpr hd
  rwa [ENNReal.toReal_ofReal (le_of_lt hε)] at hh

def pairedCylinders (ι A : Type) [MeasurableSpace A] : Set (Set ((ι → A) × (ι → A))) :=
  {s | ∃ t ∈ measurableCylinders (fun _ : ι ⊕ ι => A),
    s = (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => A)).symm ⁻¹' t}

theorem paired_cylinder_measurable {ι A : Type} [MeasurableSpace A]
    {s : Set ((ι → A) × (ι → A))} (hs : s ∈ pairedCylinders ι A) : MeasurableSet s := by
  obtain ⟨t,ht,rfl⟩ := hs
  exact (MeasurableSet.of_mem_measurableCylinders ht).preimage
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => A)).symm.measurable

theorem paired_cylinder_density {ι A : Type} [MeasurableSpace A]
    {μ : Measure ((ι → A) × (ι → A))} [IsFiniteMeasure μ]
    {s : Set ((ι → A) × (ι → A))} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ pairedCylinders ι A, μ.real (t ∆ s) < ε := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => A)
  let ν := μ.map e.symm
  obtain ⟨t,ht,hd⟩ := cylinder_density (μ:=ν) (hs.preimage e.measurable) hε
  refine ⟨e.symm ⁻¹' t, ⟨t,ht,rfl⟩,?_⟩
  have htm : MeasurableSet t := MeasurableSet.of_mem_measurableCylinders ht
  have h := Measure.map_apply (μ:=μ) e.symm.measurable (htm.symmDiff (hs.preimage e.measurable))
  rw [Set.preimage_symmDiff] at h
  have hp : e.symm ⁻¹' (e ⁻¹' s) = s := by
    ext x
    simp [e]
  rw [hp] at h
  change (μ.map e.symm (t ∆ (e ⁻¹' s))).toReal < ε at hd
  rw [h] at hd
  exact hd

#print axioms paired_cylinder_density
end ToralAbC.Nested.Descent.Shift.Paired.Native
