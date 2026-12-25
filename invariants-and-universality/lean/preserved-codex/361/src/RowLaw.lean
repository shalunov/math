import Resampling
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

namespace SingleRows
open Filter MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

abbrev fairRow : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

abbrev fair : Measure Rows := Measure.infinitePi fun _ : ℕ => fairRow
abbrev pairLaw := fair.prod fair

/-- On a finite cylinder, the old and fresh tests occupy complementary factors. -/
theorem fair_splice (a : Set ℕ) : MeasurePreserving (splice a) pairLaw fair := by
  refine ⟨splice_measurable a, Measure.eq_infinitePi (fun _ : ℕ => fairRow) ?_⟩
  intro s t ht
  have split : splice a ⁻¹' (s : Set ℕ).pi t =
      ((s.filter (· ∉ a) : Finset ℕ) : Set ℕ).pi t ×ˢ
      ((s.filter (· ∈ a) : Finset ℕ) : Set ℕ).pi t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [splice, hi.2] using h i hi.1,
        fun i hi => by simpa [splice, hi.2] using h i hi.1⟩
    · rintro ⟨x,y⟩ i hi
      unfold splice
      split
      · exact y i ⟨hi,by assumption⟩
      · exact x i ⟨hi,by assumption⟩
  rw [Measure.map_apply (splice_measurable a) (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i)), split, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ a) (fun i => fairRow (t i))

end
end SingleRows
