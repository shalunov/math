import Printed8102

/-! §8.10.1, last measure implication. The public singular witness is
already on the original Borel quotient, with the same finite projections.
Only the direction from an old null joint cylinder to a new null cylinder
is used. No comparison law on the completed quotient is needed. -/

open Set MeasureTheory
namespace FD.FiniteDetection

variable {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
  {E : ∀ i, Setoid (X i)} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem finite_null {ν : @Measure (Q E univ) (qBorel E univ)}
    (ac : ∀ n : ℕ, @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) ν ≪
      @Measure.map _ _ (qBorel E univ) (qBorel E (Iio n)) (proj E n) (qLaw E μ univ))
    (n : ℕ) {H : Set (Q E (Iio n))} (hm : MeasurableSet (q E ⁻¹' H))
    (hz : law μ (Iio n) (q E ⁻¹' H) = 0) : ν (proj E n ⁻¹' H) = 0 := by
  have hb : MeasurableSet[qBorel E (Iio n)] H := hm
  have h := ac n
  rw [borel_marginal] at h
  rw [← Measure.map_apply (measurable_proj E le_rfl n) hb]
  apply h
  rw [qLaw,Measure.map_apply (measurable_q E) hb]
  exact hz

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

/-- The separating event is itself Borel. Its pullback is null and
it cannot lie in a countable union of the printed null cylinders. -/
theorem measure_witness (hn : ¬ ∃ h, MeasureTail E μ h) :
    ∃ S : Set (Q E univ), MeasurableSet[qBorel E univ] S ∧
      law μ univ (q E ⁻¹' S) = 0 ∧ ¬Cover (msSmall μ) E S := by
  obtain ⟨ν,prob,ac,sing,_⟩ := singular_borel_8102 hn
  obtain ⟨S,hm,hzero,hfull⟩ := sing.symm
  rw [qLaw,Measure.map_apply (measurable_q E) hm] at hzero
  refine ⟨S,hm,hzero,?_⟩
  rintro ⟨C,hc,hsub⟩
  have each (i : ℕ) : ν (C i) = 0 := by
    obtain ⟨n,H,hb,hz,he⟩ := hc i
    rw [he]
    exact finite_null ac n hb hz
  have hnull := measure_mono_null hsub (measure_iUnion_null each)
  have e := measure_add_measure_compl (μ := ν) hm
  rw [hnull,hfull,zero_add,measure_univ] at e
  exact zero_ne_one e

#print axioms finite_null
#print axioms measure_witness
end FD.FiniteDetection
