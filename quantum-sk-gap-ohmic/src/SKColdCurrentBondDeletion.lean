module
public import SKColdCurrentSpinExpansion

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

variable {V : Type} [Fintype V]

def spinPartition (H : (V → Parity) → ℝ) (A : V → Parity) : ℝ :=
  ∑ σ : V → Parity, Real.exp (H σ) * spinChar (spinDot σ A)

def spinExpect (H : (V → Parity) → ℝ) (A : V → Parity) : ℝ :=
  spinPartition H A / spinPartition H 0

theorem spinPartition_empty_pos (H : (V → Parity) → ℝ) :
    0 < spinPartition H 0 := by
  unfold spinPartition
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro σ _
  simpa [spinDot] using Real.exp_pos (H σ)

def spinEvenExp (d : ℝ) := (Real.exp d + Real.exp (-d))/2
def spinOddExp (d : ℝ) := (Real.exp d - Real.exp (-d))/2

theorem spinOddExp_nonneg {d : ℝ} (h : 0≤d) : 0≤spinOddExp d := by
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

theorem exp_mul_spinChar (d : ℝ) (q : Parity) :
    Real.exp (d*spinChar q)=spinEvenExp d+spinOddExp d*spinChar q := by
  rcases parity_cases q with rfl|rfl
  · simp only [spinChar_zero,mul_one,spinEvenExp,spinOddExp]
    ring
  · simp only [spinChar_one,mul_neg_one,spinEvenExp,spinOddExp]
    ring

def tiltBond (H : (V → Parity) → ℝ) (B : V → Parity) (d : ℝ) :
    (V → Parity) → ℝ := fun σ => H σ + d*spinChar (spinDot σ B)

/-- Exact original-spin finite bond insertion identity; the normalized
monotonicity direction needs only the covariance inequality for that bond. -/
theorem partition_tiltBond (H : (V → Parity) → ℝ) (A B : V → Parity) (d : ℝ) :
    spinPartition (tiltBond H B d) A =
      spinEvenExp d*spinPartition H A + spinOddExp d*spinPartition H (A+B) := by
  simp only [spinPartition,Finset.mul_sum,←Finset.sum_add_distrib,tiltBond,
    Real.exp_add,exp_mul_spinChar,spinDot_add_right,spinChar_add]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- The GKS source partition inequality implies exact boundary bond deletion
for the normalized spin expectation. The condition is kept explicit until the
absolute spin-to-current expansion is checked. -/
theorem spinExpect_le_insert_bond (H : (V → Parity) → ℝ) (A B : V → Parity) {d : ℝ}
    (hd : 0≤d) (hGKS : spinPartition H A * spinPartition H B ≤
      spinPartition H (A+B)*spinPartition H 0) :
    spinExpect H A ≤ spinExpect (tiltBond H B d) A := by
  unfold spinExpect
  apply (div_le_div_iff₀ (spinPartition_empty_pos H) (spinPartition_empty_pos _)).2
  rw [partition_tiltBond,partition_tiltBond,zero_add]
  have he := mul_le_mul_of_nonneg_left hGKS (spinOddExp_nonneg hd)
  calc
    _ = spinEvenExp d * (spinPartition H A * spinPartition H 0) +
          spinOddExp d * (spinPartition H A * spinPartition H B) := by ring
    _ ≤ spinEvenExp d * (spinPartition H A * spinPartition H 0) +
          spinOddExp d * (spinPartition H (A+B) * spinPartition H 0) := by linarith only [he]
    _ = _ := by ring

end SKCold.Current
end

#print axioms SKCold.Current.partition_tiltBond
#print axioms SKCold.Current.spinExpect_le_insert_bond
