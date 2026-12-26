import PosQ
import PosDensity
import PosMeasure

open MeasureTheory Set
open scoped symmDiff ENNReal
namespace FD

variable {X : ℕ → Type} (E : ∀ i, Setoid (X i)) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i))

/-- Borel law on the actual joint quotient of the coordinates indexed by A. -/
noncomputable def qLaw (A : Set ℕ) : @Measure (Q E A) (qBorel E A) :=
  @Measure.map _ _ _ (qBorel E A) (q E) (law μ A)

/-- All full quotient events with a completed-measurable pullback. -/
@[instance_reducible] noncomputable def qComplete : MeasurableSpace (Q E univ) :=
  MeasurableSpace.map (q E) (NullMeasurableSpace.instMeasurableSpace (μ := law μ univ))

theorem le_qComplete : qBorel E univ ≤ qComplete E μ :=
  fun _ hs => (measurable_q E hs).nullMeasurableSet

theorem measurable_qComplete : @Measurable (NullMeasurableSpace _ (law μ univ)) _
    _ (qComplete E μ) (q E) := fun _ hs => hs

noncomputable def qCompleteLaw : @Measure (Q E univ) (qComplete E μ) :=
  @Measure.map (NullMeasurableSpace _ (law μ univ)) _ _ (qComplete E μ)
    (q E) (law μ univ).completion

/-- Head approximation in terms of pullbacks, with pointwise quotient cylinder cover. -/
def PullCover (h : ℕ) (M : MeasurableSpace (Q E univ)) : Prop :=
  ∀ S : Set (Q E univ), MeasurableSet[M] S → ∃ T : Set (Q E (Iio h)),
    MeasurableSet (q E ⁻¹' T) ∧ ∃ C : ℕ → Set (Q E univ),
    (∀ i, ∃ n : ℕ, ∃ U : Set (Q E (Iio n)), MeasurableSet (q E ⁻¹' U) ∧
      law μ (Iio n) (q E ⁻¹' U) = 0 ∧ C i = proj E n ⁻¹' U) ∧
    S ∆ (proj E h ⁻¹' T) ⊆ ⋃ i, C i

theorem quot_detect (h : ℕ) {M : MeasurableSpace (Q E univ)}
    {ρ : @Measure _ M}
    (hρ : ∀ n, @Measure.map _ _ M (qBorel E (Iio n)) (proj E n) ρ = qLaw E μ (Iio n))
    (D : PullCover E μ h M) :
    @Detect _ _ M (fun n => qBorel E (Iio n)) (proj E) h ρ := by
  intro S hs
  obtain ⟨T, ht, C, hc, he⟩ := D S hs
  refine ⟨T, ht, C, fun i => ?_, he⟩
  obtain ⟨n, U, hu, hz, eq⟩ := hc i
  refine ⟨n, U, hu, ?_, eq⟩
  rw [hρ n, qLaw, Measure.map_apply (measurable_q E) hu]
  exact hz

variable [∀ i, IsProbabilityMeasure (μ i)]

instance qLaw_prob (A : Set ℕ) : IsProbabilityMeasure (qLaw E μ A) := by
  constructor
  rw [qLaw, Measure.map_apply (measurable_q E) MeasurableSet.univ, preimage_univ, measure_univ]

instance qCompleteLaw_prob : IsProbabilityMeasure (qCompleteLaw E μ) := by
  constructor
  rw [qCompleteLaw, Measure.map_apply (measurable_qComplete E μ) MeasurableSet.univ]
  exact measure_univ (μ := law μ univ)

theorem borel_marginal (n : ℕ) :
    @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) (qLaw E μ univ) =
      qLaw E μ (Iio n) := by
  have hr : Measurable (rest (X := X) (subset_univ (Iio n))) := by
    unfold rest
    fun_prop
  rw [qLaw, Measure.map_map (measurable_proj E le_rfl n) (measurable_q E),
    qLaw, ← law_rest μ (subset_univ (Iio n)), Measure.map_map (measurable_q E) hr]
  rfl

theorem complete_marginal (n : ℕ) :
    @Measure.map _ _ (qComplete E μ) (qBorel E (Iio n)) (proj E n) (qCompleteLaw E μ) =
      qLaw E μ (Iio n) := by
  rw [← borel_marginal E μ n]
  letI := qBorel E (Iio n)
  apply Measure.ext
  intro U hu
  rw [Measure.map_apply (measurable_proj E (le_qComplete E μ) n) hu,
    Measure.map_apply (measurable_proj E le_rfl n) hu, qCompleteLaw, qLaw,
    Measure.map_apply (measurable_qComplete E μ) (measurable_proj E (le_qComplete E μ) n hu),
    Measure.map_apply (measurable_q E) (measurable_proj E le_rfl n hu)]
  rfl

theorem borel_detect (h : ℕ) (D : PullCover E μ h (qBorel E univ)) :
    @Detect _ _ (qBorel E univ) (fun n => qBorel E (Iio n)) (proj E) h (qLaw E μ univ) :=
  quot_detect E μ h (borel_marginal E μ) D

theorem complete_detect (h : ℕ) (D : PullCover E μ h (qComplete E μ)) :
    @Detect _ _ (qComplete E μ) (fun n => qBorel E (Iio n)) (proj E) h (qCompleteLaw E μ) :=
  quot_detect E μ h (complete_marginal E μ) D

#print axioms le_qComplete
#print axioms measurable_qComplete
#print axioms quot_detect
#print axioms qLaw_prob
#print axioms qCompleteLaw_prob
#print axioms borel_marginal
#print axioms complete_marginal
#print axioms borel_detect
#print axioms complete_detect
end FD
