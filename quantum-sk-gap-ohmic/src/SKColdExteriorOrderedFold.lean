module
public import SKColdActualExteriorVariation
public import SKColdCurrentOpenMeshCompare
public import SKColdPhysicalRenewalTightness

@[expose] public section
noncomputable section
open Finset Set
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open Winding

/-- The full Gibbs spin expectation has absolute value at most one;
this branch uses the upper bound, without assuming ferromagnetism. -/
theorem normalized_spin_expect_le_one {V : Type} [Fintype V]
    (H : (V→Parity)→ℝ) (A : V→Parity) : spinExpect H A≤1 := by
  apply (div_le_one (spinPartition_empty_pos H)).mpr
  unfold spinPartition
  apply Finset.sum_le_sum
  intro σ _
  have hc : spinChar (spinDot σ A)≤1 := by
    rcases parity_cases (spinDot σ A) with h|h <;> rw [h] <;> norm_num [spinChar]
  have h0 : spinDot σ (0 : V→Parity)=0 := by simp [spinDot]
  rw [h0,spinChar_zero]
  exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem spin_expect_pair_swap {V : Type} [Fintype V] (H : (V→Parity)→ℝ) (i j : V) :
    spinExpect H (endpointParity i j)=spinExpect H (endpointParity j i) := by
  simp only [endpointParity,add_comm]

/-- The two Lebowitz orientations of symmetric ordered half-bonds have
exactly one fully weighted double sum; no factor of two is lost. -/
theorem double_ordered_half_fold {V : Type} [Fintype V]
    (A : V→V→ℝ) (hA : ∀ i j,A i j=A j i) (F G : V→ℝ) :
    (∑ i : V,∑ j : V,(A i j / 2)*(F i*G j+F j*G i)) =
      ∑ i : V,∑ j : V,A i j*F i*G j := by
  simp only [mul_add,Finset.sum_add_distrib]
  have h₁ : (∑ i : V,∑ j : V,A i j / 2*(F j*G i)) =
      ∑ i : V,∑ j : V,A i j / 2*(F i*G j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
  rw [h₁,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Extend a finite lattice double sum to the same full lattice sum
without turning the finite window into a wired or periodic boundary. -/
theorem finite_double_sum_le_lattice {V : Type} [Fintype V] (e : V ↪ ℤ)
    (F : ℤ→ℤ→ℝ≥0∞) :
    (∑ i : V,∑ j : V,F (e i) (e j)) ≤ ∑' i : ℤ,∑' j : ℤ,F i j := by
  have hi (G : ℤ→ℝ≥0∞) : (∑ i : V,G (e i))≤∑' i : ℤ,G i := by
    simpa only [Finset.sum_map] using ENNReal.sum_le_tsum (f:=G) (Finset.univ.map e)
  exact (Finset.sum_le_sum fun i _=>hi (F (e i))).trans (hi (fun i=>∑' j,F i j))

end SKCold.Current
end

#print axioms SKCold.Current.normalized_spin_expect_le_one
#print axioms SKCold.Current.spin_expect_pair_swap
#print axioms SKCold.Current.double_ordered_half_fold
#print axioms SKCold.Current.finite_double_sum_le_lattice
