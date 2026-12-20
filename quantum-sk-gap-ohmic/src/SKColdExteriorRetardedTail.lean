module
public import SKColdWindingConvolution

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

private def subEquiv (i : ℤ) : ℤ ≃ ℤ :=
  { toFun := fun j => i-j
    invFun := fun j => i-j
    left_inv := fun j => by change i-(i-j)=j; omega
    right_inv := fun j => by change i-(i-j)=j; omega }

private theorem sub_row_mass (K : ℤ → ℝ≥0∞) (i : ℤ) :
    (∑' j : ℤ,K (i-j))=mass K := (subEquiv i).tsum_eq K

private theorem sub_col_mass (K : ℤ → ℝ≥0∞) (j : ℤ) :
    (∑' i : ℤ,K (i-j))=mass K := (Equiv.addRight (-j)).tsum_eq K

private theorem twoEnds_far_le (h R : ℝ) (i j : ℤ) :
    (if R < |h*(i:ℝ)| ∨ R < |h*(j:ℝ)| then (1:ℝ≥0∞) else 0) ≤ far h R i+far h R j := by
  unfold far
  by_cases hi : R < |h*(i:ℝ)|
  · rw [if_pos (Or.inl hi),if_pos hi]
    exact le_add_of_nonneg_right zero_le
  · by_cases hj : R < |h*(j:ℝ)|
    · rw [if_pos (Or.inr hj),if_neg hi,if_pos hj,zero_add]
    · rw [if_neg (not_or_intro hi hj),if_neg hi,if_neg hj,zero_add]

/-- Keeping all free nearest-neighbor bonds, the exterior retarded
interpolation derivative is paid for by the two ordinary-time renewal
tails. F and G are h-scaled covariance rows, bounded entrywise by h; K is
h-scaled sampled retarded bath. This bound is independent of the free
bond strength and of the ambient volume. -/
theorem exterior_retarded_row_bound {h R : ℝ} (hh : 0<h) (K F G : ℤ → ℝ≥0∞)
    (hF : ∀ x,F x≤ENNReal.ofReal h) (hG : ∀ x,G x≤ENNReal.ofReal h) :
    (∑' i : ℤ,∑' j : ℤ,
      (if R < |h*(i:ℝ)| ∨ R < |h*(j:ℝ)| then (1:ℝ≥0∞) else 0)*
        (K (i-j)*F i*G j/ENNReal.ofReal h)) ≤
      mass K*(tail h R F+tail h R G) := by
  let H := ENNReal.ofReal h
  have hH : H≠0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hHf : H≠∞ := ENNReal.ofReal_ne_top
  have hf (i : ℤ) : F i/H≤1 := by
    rw [div_eq_mul_inv,←ENNReal.mul_inv_cancel hH hHf]
    exact mul_le_mul_of_nonneg_right (hF i) zero_le
  have hg (j : ℤ) : G j/H≤1 := by
    rw [div_eq_mul_inv,←ENNReal.mul_inv_cancel hH hHf]
    exact mul_le_mul_of_nonneg_right (hG j) zero_le
  have hleft (i j : ℤ) : K (i-j)*F i*G j/H≤K (i-j)*F i := by
    calc
      _ = (K (i-j)*F i)*(G j/H) := by simp only [div_eq_mul_inv,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hg j) zero_le).trans_eq (mul_one _)
  have hright (i j : ℤ) : K (i-j)*F i*G j/H≤K (i-j)*G j := by
    rw [mul_right_comm (K (i-j)) (F i) (G j)]
    calc
      _ = (K (i-j)*G j)*(F i/H) := by simp only [div_eq_mul_inv,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hf i) zero_le).trans_eq (mul_one _)
  calc
    _ ≤ ∑' i : ℤ,∑' j : ℤ,
      (far h R i*(K (i-j)*F i)+far h R j*(K (i-j)*G j)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.tsum_le_tsum
      intro j
      calc
        _ ≤ (far h R i+far h R j)*(K (i-j)*F i*G j/H) :=
          mul_le_mul_of_nonneg_right (twoEnds_far_le h R i j) zero_le
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hleft i j) zero_le)
            (mul_le_mul_of_nonneg_left (hright i j) zero_le)
    _ = _ := by
      simp only [ENNReal.tsum_add,mul_add]
      congr 1
      · have hs (i j : ℤ) : far h R i*(K (i-j)*F i) = (far h R i*F i)*K (i-j) := by ac_rfl
        simp_rw [hs,ENNReal.tsum_mul_left,sub_row_mass,ENNReal.tsum_mul_right,←tail_weighted]
        exact mul_comm _ _
      · rw [ENNReal.tsum_comm]
        have hs (i j : ℤ) : far h R j*(K (i-j)*G j) = (far h R j*G j)*K (i-j) := by ac_rfl
        simp_rw [hs,ENNReal.tsum_mul_left,sub_col_mass,ENNReal.tsum_mul_right,←tail_weighted]
        exact mul_comm _ _

end SKCold.Winding
end
#print axioms SKCold.Winding.exterior_retarded_row_bound
