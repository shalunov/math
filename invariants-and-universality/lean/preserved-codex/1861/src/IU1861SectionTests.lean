import IU743TwoPrescribedDiffuseMarginals

/-! The two largeness tests and the positive and nonmeager field steps
of Theorem 18.6.1 (return.tex, Mixed section hypotheses).
The two fixed answers are obtained in their own coordinates. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology

namespace InvariantsUniversality.PrimeExtension

variable (P : Cantor → Set (ℕ → ℕ))
  (m : MeasurableSet {q : Cantor × (ℕ → ℕ) | q.2 ∈ P q.1})
  (ν : Measure (ℕ → ℕ)) [IsProbabilityMeasure ν]
  (inv : ∀ x y, (bitsDiff x y).Finite → P x = P y)

include m

theorem section_positive_borel : MeasurableSet {x | 0 < ν (P x)} := by
  have mp : Measurable (fun x => ν (P x)) := measurable_measure_prodMk_left m
  exact measurableSet_lt measurable_const mp

theorem section_nonmeagre_borel : MeasurableSet {x | ¬ IsMeagre (P x)} := by
  have mt := BorelCategory.measurableSet_largeParameters m isOpen_univ
  have sec (x : Cantor) :
      BorelCategory.Section {q : Cantor × (ℕ → ℕ) | q.2 ∈ P q.1} x = P x := by
    ext y
    rfl
  simpa only [BorelCategory.largeParameters, inter_univ, sec] using mt

include inv

/-- Fubini gives a positive horizontal section. Finite-flip invariance
makes that same section conull. -/
theorem positive_field_fixed_Haar (h : ∀ x, 0 < ν (P x)) :
    ∃ y, ∀ᵐ x ∂JPCube.fairHaar, y ∈ P x := by
  by_contra hn
  have small (y : ℕ → ℕ) : ∀ᵐ x ∂JPCube.fairHaar, y ∉ P x := by
    let A := {x | y ∈ P x}
    have mA : MeasurableSet A := m.preimage (measurable_id.prodMk measurable_const)
    have e (x z : Cantor) (hxz : (bitsDiff x z).Finite) : x ∈ A ↔ z ∈ A := by
      change y ∈ P x ↔ y ∈ P z
      rw [inv x z hxz]
    rcases smooth_single_row_zero_one A mA e with h0 | h1
    · change Aᶜ ∈ ae JPCube.fairHaar
      rwa [mem_ae_iff, compl_compl]
    · exact (hn ⟨y,show A ∈ ae JPCube.fairHaar from mem_ae_iff.mpr h1⟩).elim
  have rev : ∀ᵐ x ∂JPCube.fairHaar, ∀ᵐ y ∂ν, y ∉ P x :=
    (Measure.ae_ae_comm (p := fun x y => y ∉ P x) m.compl).mpr (Eventually.of_forall small)
  obtain ⟨x,hx⟩ := rev.exists
  change (P x)ᶜ ∈ ae ν at hx
  rw [mem_ae_iff, compl_compl] at hx
  exact (h x).ne' hx

/-- Kuratowski–Ulam gives a nonmeager horizontal section. The category
zero-one law makes that same section comeager. -/
theorem nonmeagre_field_fixed_category (h : ∀ x, ¬ IsMeagre (P x)) :
    ∃ y, ∀ᶠ x in residual Cantor, y ∈ P x := by
  by_contra hn
  have small (y : ℕ → ℕ) : ∀ᶠ x in residual Cantor, y ∉ P x := by
    let A := {x | y ∈ P x}
    have mA : MeasurableSet A := m.preimage (measurable_id.prodMk measurable_const)
    have e (x z : Cantor) (hxz : (bitsDiff x z).Finite) : x ∈ A ↔ z ∈ A := by
      change y ∈ P x ↔ y ∈ P z
      rw [inv x z hxz]
    exact (AnchorLookup.e0_zero_one_on_residual (C := univ) univ_mem mA
      (fun x _ z _ hxz => e x z hxz)).resolve_right (fun hy => hn ⟨y,hy⟩)
  have rev : ∀ᶠ x in residual Cantor, ∀ᶠ y in residual (ℕ → ℕ), y ∉ P x :=
    m.compl.baireMeasurableSet.eventually_eventually_swap.mpr (Eventually.of_forall small)
  obtain ⟨x,hx⟩ := (dense_of_mem_residual rev).nonempty
  exact h x hx

#check section_positive_borel
#check section_nonmeagre_borel
#check positive_field_fixed_Haar
#check nonmeagre_field_fixed_category

#print axioms section_positive_borel
#print axioms section_nonmeagre_borel
#print axioms positive_field_fixed_Haar
#print axioms nonmeagre_field_fixed_category

end InvariantsUniversality.PrimeExtension
