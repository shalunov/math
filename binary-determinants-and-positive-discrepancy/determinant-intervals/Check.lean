module

public import BinaryRange

public section

/-! Check the full statement with the model unfolded and the real power explicit. -/
namespace IntervalCheck

theorem exact_statement :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
        |(k : ℝ)| ≤ Real.exp (((n : ℝ) / 2) * Real.log ((n : ℝ) / 4)
          - C * (n : ℝ) / Real.rpow (Real.log (n : ℝ)) A) →
        (∃ B : Matrix (Fin n) (Fin n) ℤ, (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.det = k) ∧
        (∀ i j : Fin n, ∃ U : Matrix (Fin n) (Fin n) ℤ,
          (∀ r s, U r s = 0 ∨ U r s = 1) ∧
          (U.det = 1 ∨ U.det = -1) ∧ U⁻¹ i j = k) :=
  BinaryRange.theorem1_3

/-- The very same inverse is a two-sided integral inverse. -/
theorem explicit_inverse :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
        |(k : ℝ)| ≤ Real.exp (((n : ℝ) / 2) * Real.log ((n : ℝ) / 4)
          - C * (n : ℝ) / Real.rpow (Real.log (n : ℝ)) A) →
        (∃ B : Matrix (Fin n) (Fin n) ℤ, (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.det = k) ∧
        (∀ i j : Fin n, ∃ U V : Matrix (Fin n) (Fin n) ℤ,
          (∀ r s, U r s = 0 ∨ U r s = 1) ∧ (U.det = 1 ∨ U.det = -1) ∧
          U * V = 1 ∧ V * U = 1 ∧ V i j = k) := by
  intro A hA
  obtain ⟨C, hC, N, hN⟩ := exact_statement A hA
  refine ⟨C, hC, N, ?_⟩
  intro n hn k hk
  obtain ⟨hB, hU⟩ := hN n hn k hk
  refine ⟨hB, ?_⟩
  intro i j
  obtain ⟨U, hb, hd, hi⟩ := hU i j
  have hu : IsUnit U.det := Int.isUnit_iff.mpr hd
  exact ⟨U, U⁻¹, hb, hd, Matrix.mul_nonsing_inv U hu, Matrix.nonsing_inv_mul U hu, hi⟩

#check BinaryRange.theorem1_3
#check exact_statement
#check explicit_inverse
#print axioms BinaryRange.Had.paley
#print axioms BinaryRange.eventual_sizes
#print axioms BinaryRange.eventual_bounds
#print axioms BinaryRange.tensor_holes
#print axioms BinaryRange.shifted_system
#print axioms BinaryRange.binary_blocks
#print axioms BinaryRange.binary_update
#print axioms BinaryRange.eliminate_blocks
#print axioms BinaryRange.output_powers
#print axioms BinaryRange.endpoints
#print axioms BinaryRange.finite_range
#print axioms BinaryRange.theorem1_3
#print axioms exact_statement
#print axioms explicit_inverse

end IntervalCheck
