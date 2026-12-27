import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function Set Filter MeasureTheory
open scoped symmDiff

theorem measureReal_le_gap {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (s t : Set X) : μ.real s ≤ μ.real t + μ.real (s ∆ t) := by
  have h : s ⊆ t ∪ (s ∆ t) := by
    intro x hx
    by_cases ht : x ∈ t
    · exact Or.inl ht
    · exact Or.inr (Or.inl ⟨hx,ht⟩)
  exact (measureReal_mono h).trans (measureReal_union_le _ _)

theorem invariant_approx_error {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : f ⁻¹' s = s) (n : Nat) :
    μ.real (t ∆ ((f^[n]) ⁻¹' t)) ≤ 2 * μ.real (t ∆ s) := by
  have he : (f^[n]) ⁻¹' s = s := by
    rw [Set.preimage_iterate_eq]
    exact iterate_fixed h n
  have hm := (hf.iterate n).measureReal_preimage (ht.symmDiff hs).nullMeasurableSet
  rw [Set.preimage_symmDiff,he,symmDiff_comm ((f^[n]) ⁻¹' t) s] at hm
  have hb := measureReal_symmDiff_le (μ:=μ) (s:=t) (t:=s) ((f^[n]) ⁻¹' t)
  rw [hm] at hb
  linarith

theorem ergodic_of_cylinder_variance {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    (C : Set (Set X)) (hmeas : ∀ t ∈ C, MeasurableSet t)
    (hdense : ∀ (s : Set X), MeasurableSet s → ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ C, μ.real (t ∆ s) < ε)
    (hvar : ∀ t ∈ C, ∃ n : Nat,
      2* μ.real t * (1 - μ.real t) ≤ 64 * μ.real (t ∆ ((f^[n]) ⁻¹' t))) :
    Ergodic f μ := by
  apply Ergodic.of_preimage_eq hf
  intro s hs hfs
  let p := μ.real s
  have hpn : 0 ≤ p := measureReal_nonneg
  have hpu : p ≤ 1 := by
    have h := measureReal_mono (μ:=μ) (subset_univ s)
    rwa [probReal_univ] at h
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : p = 0
  · right
    apply ae_iff.mpr
    have hh : {x | ¬ x ∉ s} = s := by ext x; simp
    rw [hh]
    exact (measureReal_eq_zero_iff (μ:=μ)).mp h0
  by_cases h1 : p = 1
  · left
    apply ae_iff.mpr
    have hs0 : μ.real sᶜ = 0 := by rw [measureReal_compl hs,probReal_univ,← show p = μ.real s from rfl,h1,sub_self]
    exact (measureReal_eq_zero_iff (μ:=μ)).mp hs0
  exfalso
  have hp0 : 0 < p := lt_of_le_of_ne hpn (Ne.symm h0)
  have hp1 : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hpu h1)
  let ε := min (p/2) (min ((1-p)/2) (p*(1-p)/512))
  have hε : 0 < ε := lt_min (div_pos hp0 (by norm_num)) (lt_min (div_pos hp1 (by norm_num))
    (div_pos (mul_pos hp0 hp1) (by norm_num)))
  obtain ⟨t, ht, hnear⟩ := hdense s hs ε hε
  let q := μ.real t
  let d := μ.real (t ∆ s)
  have hε₁ : ε ≤ p/2 := min_le_left _ _
  have hε₂ : ε ≤ (1-p)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ p*(1-p)/512 := (min_le_right _ _).trans (min_le_right _ _)
  have hpq : p ≤ q+d := by
    have h := measureReal_le_gap (μ:=μ) s t
    rwa [symmDiff_comm s t] at h
  have hqp : q ≤ p+d := measureReal_le_gap t s
  have ha : p/2 ≤ q := by linarith
  have hb : (1-p)/2 ≤ 1-q := by linarith
  have hc := mul_le_mul ha hb (by linarith : 0 ≤ (1-p)/2) (by linarith : 0 ≤ q)
  obtain ⟨n, hn⟩ := hvar t ht
  have he := invariant_approx_error hf hs (hmeas t ht) hfs n
  have hpos : 0 < p*(1-p) := mul_pos hp0 hp1
  linarith only [hc,hn,he,hpos,hnear,hε₃]

#print axioms ergodic_of_cylinder_variance
end ToralAbC.Nested.Descent.Shift.Paired.Native
