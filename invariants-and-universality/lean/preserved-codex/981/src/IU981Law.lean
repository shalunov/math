import IU981Base
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure

/-! Theorem 9.8.1, Source/InvariantChoice.tex 2373–2378.
The law is the product of geometric laws with success probability
1 / (n + 2)² at coordinate n. The same cutoff estimate handles singletons. -/

namespace InvariantsUniversality.DoubleLarge
open MeasureTheory ProbabilityTheory Set
noncomputable section

private theorem success_lt (n : ℕ) : 1 / ((n : ℝ) + 2)^2 < 1 := by
  have h : 1 < (n : ℝ) + 2 := one_lt_two.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ h (by decide))

private def success (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2)^2, by positivity, (success_lt n).le⟩

private theorem success_ne_zero (n : ℕ) : success n ≠ 0 := by
  intro h
  have hp : 0 < 1 / ((n : ℝ) + 2)^2 := by positivity
  exact hp.ne (congrArg Subtype.val h.symm)

private theorem success_ne_one (n : ℕ) : success n ≠ 1 := by
  intro h
  exact (success_lt n).ne (congrArg Subtype.val h)

private abbrev law : Measure B :=
  Measure.infinitePi (fun n : ℕ => geometricMeasure (success n))

private theorem law_full : Measure.IsOpenPosMeasure law := by
  constructor
  rintro U ho ⟨y, hy⟩
  obtain ⟨_, ⟨x, n, rfl⟩, _, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hy ho
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [PiNat.cylinder_eq_pi, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [geometricMeasure_singleton (success_ne_zero i)]
  exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos (success_ne_zero i) (success_ne_one i) _)).ne'

private def cutoff (F : ℕ → Finset ℕ) (m : ℕ) : Set B :=
  {y | ∀ n ≥ m, y n ∈ F n}

private theorem cutoff_closed (F : ℕ → Finset ℕ) (m : ℕ) : IsClosed (cutoff F m) :=
  isClosed_set_pi (i := Ici m) (s := fun n => (F n : Set ℕ))
    (fun n _ => (F n).finite_toSet.isClosed)

private theorem cutoff_bound (F : ℕ → Finset ℕ) (hF : ∀ n, (F n).card ≤ n + 1)
    (m n : ℕ) (hmn : m ≤ n) :
    law.real (cutoff F m) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2)^2 := by
  let ν := geometricMeasure (success n)
  calc
    law.real (cutoff F m)
        ≤ law.real ((fun y : B => y n) ⁻¹' (F n : Set ℕ)) :=
      measureReal_mono (fun _ hy => hy n hmn)
    _ = ν.real (F n : Set ℕ) := by
      rw [← map_measureReal_apply (measurable_pi_apply n) (F n).finite_toSet.measurableSet,
        law, Measure.infinitePi_map_eval]
    _ ≤ ∑ k ∈ F n, ν.real {k} := by
      rw [← biUnion_of_singleton (F n : Set ℕ)]
      exact measureReal_biUnion_finset_le (F n) (fun k => {k})
    _ ≤ ∑ _k ∈ F n, (success n : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [show ν = geometricMeasure (success n) from rfl,
        geometricMeasure_real_singleton (success_ne_zero n)]
      exact mul_le_of_le_one_left (success n).property.1
        (pow_le_one₀ (sub_nonneg.mpr (success n).property.2)
          (sub_le_self _ (success n).property.1))
    _ = ((F n).card : ℝ) * (success n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (success n : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hF n) (success n).property.1
    _ = ((n : ℝ) + 1) / ((n : ℝ) + 2)^2 := by
      change ((n : ℝ) + 1) * (1 / ((n : ℝ) + 2)^2) = _
      rw [← mul_div_assoc, mul_one]

private theorem cutoff_null (F : ℕ → Finset ℕ) (hF : ∀ n, (F n).card ≤ n + 1)
    (m : ℕ) : law (cutoff F m) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top law _)).mp
  by_contra h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))
  let n := max m k
  have hn : (k : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right m k)
  have h₁ : (n : ℝ) + 1 ≤ n + 2 := add_le_add_right one_lt_two.le _
  apply (not_le_of_gt hk)
  calc
    law.real (cutoff F m) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2)^2 :=
      cutoff_bound F hF m n (le_max_left _ _)
    _ ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq]
      exact mul_le_mul h₁ ((add_le_add_left hn 1).trans h₁) (by positivity) (by positivity)

/-- One fixed atomless full-support probability works simultaneously for every slalom. -/
theorem fixedLaw : ∃ μ : ProbabilityMeasure B,
    NullSingletonClass (μ : Measure B) ∧ Measure.IsOpenPosMeasure (μ : Measure B) ∧
    ∀ s : B, IsMeagre {y | Catches s y} ∧ (μ : Measure B) {y | Catches s y} = 0 := by
  have : Measure.IsOpenPosMeasure law := law_full
  refine ⟨law.toProbabilityMeasure, ⟨fun y => ?_⟩, law_full, fun s => ?_⟩
  · apply measure_mono_null _ (cutoff_null (fun n => {y n}) (by simp) 0)
    rintro z rfl n _
    exact Finset.mem_singleton_self _
  · have heq : {y | Catches s y} = ⋃ m, cutoff (row s) m := by
      ext y
      simp only [mem_ofPred_eq, Catches, mem_iUnion, cutoff]
    rw [heq]
    refine ⟨isMeagre_iUnion (fun m => ?_), measure_iUnion_null (cutoff_null (row s) (row_card s))⟩
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, (cutoff_closed _ _).closure_eq]
    exact isOpen_interior.eq_empty_of_measure_zero
      (measure_mono_null interior_subset (cutoff_null (row s) (row_card s) m))

#print axioms fixedLaw

end
end InvariantsUniversality.DoubleLarge
