import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Set
open scoped ENNReal symmDiff
namespace FD
variable {Q : Type} {K : ℕ → Type} [MeasurableSpace Q] [∀ n, MeasurableSpace (K n)]

/-- The error is covered pointwise by null Borel cylinders of varying lengths. -/
def Detect (π : ∀ n, Q → K n) (h : ℕ) (ρ : Measure Q) : Prop :=
  ∀ S : Set Q, MeasurableSet S → ∃ T : Set (K h), MeasurableSet T ∧
    ∃ C : ℕ → Set Q, (∀ i, ∃ n : ℕ, ∃ U : Set (K n),
      MeasurableSet U ∧ ρ.map (π n) U = 0 ∧ C i = π n ⁻¹' U) ∧
      S ∆ (π h ⁻¹' T) ⊆ ⋃ i, C i

variable {π : ∀ n, Q → K n} {h : ℕ} {ρ ν : Measure Q}

/-- A single head event works simultaneously for all laws satisfying the marginal condition. -/
theorem Detect.simultaneous (D : Detect π h ρ) (hm : ∀ n, Measurable (π n))
    {S : Set Q} (hS : MeasurableSet S) :
    ∃ T : Set (K h), MeasurableSet T ∧ ∀ τ : Measure Q,
      (∀ n, τ.map (π n) ≪ ρ.map (π n)) → S =ᵐ[τ] (π h ⁻¹' T) := by
  obtain ⟨T, ht, C, hc, hs⟩ := D S hS
  refine ⟨T, ht, fun τ hl => measure_symmDiff_eq_zero_iff.mp
    (measure_mono_null hs (measure_iUnion_null fun i => ?_))⟩
  obtain ⟨n, U, hu, hz, he⟩ := hc i
  rw [he, ← Measure.map_apply (hm n) hu]
  exact hl n hz

/-- The density on the head is unique modulo its actual marginal. -/
theorem head_unique {H : Type} [MeasurableSpace H] {p : Q → H} (hp : Measurable p)
    [IsFiniteMeasure ρ] {g : H → ℝ≥0∞} (hg : Measurable g)
    (he : ν = ρ.withDensity (g ∘ p)) :
    (ν.map p).rnDeriv (ρ.map p) =ᵐ[ρ.map p] g := by
  have e : ν.map p = (ρ.map p).withDensity g := by
    ext T ht
    rw [he, Measure.map_apply hp ht, withDensity_apply _ (hp ht),
      withDensity_apply _ ht, setLIntegral_map ht hg hp]
    rfl
  rw [e]
  exact Measure.rnDeriv_withDensity _ hg

variable [IsFiniteMeasure ρ] [IsFiniteMeasure ν]

theorem Detect.densityRN (D : Detect π h ρ) (hm : ∀ n, Measurable (π n))
    (hac : ∀ n, ν.map (π n) ≪ ρ.map (π n)) :
    ν = ρ.withDensity ((ν.map (π h)).rnDeriv (ρ.map (π h)) ∘ π h) := by
  ext S hs
  obtain ⟨T, ht, he⟩ := D.simultaneous hm hs
  rw [measure_congr (he ν hac),
    measure_congr (he _ fun n => (withDensity_absolutelyContinuous _ _).map (hm n)),
    withDensity_apply _ (hm h ht), ← Measure.map_apply (hm h) ht,
    ← Measure.setLIntegral_rnDeriv' (hac h) ht,
    setLIntegral_map ht (Measure.measurable_rnDeriv _ _) (hm h)]
  rfl

theorem Detect.density (D : Detect π h ρ) (hm : ∀ n, Measurable (π n)) :
    (∀ n, ν.map (π n) ≪ ρ.map (π n)) ↔
    ∃ g : K h → ℝ≥0∞, Measurable g ∧ ν = ρ.withDensity (g ∘ π h) ∧
      (∫⁻ x, g x ∂ρ.map (π h)) = ν univ := by
  constructor
  · intro hac
    refine ⟨_, Measure.measurable_rnDeriv _ _, D.densityRN hm hac, ?_⟩
    rw [Measure.lintegral_rnDeriv (hac h), Measure.map_apply (hm h) MeasurableSet.univ,
      preimage_univ]
  · rintro ⟨g, _, rfl, _⟩ n
    exact (withDensity_absolutelyContinuous _ _).map (hm n)

theorem Detect.ac (D : Detect π h ρ) (hm : ∀ n, Measurable (π n)) :
    (∀ n, ν.map (π n) ≪ ρ.map (π n)) ↔ ν ≪ ρ := by
  refine ⟨fun hac => ?_, fun hac n => hac.map (hm n)⟩
  exact (D.densityRN hm hac).symm ▸ withDensity_absolutelyContinuous _ _

#print axioms Detect.simultaneous
#print axioms head_unique
#print axioms Detect.densityRN
#print axioms Detect.density
#print axioms Detect.ac
end FD
