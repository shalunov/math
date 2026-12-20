module
public import SKProjectedCropTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {n : ℕ}

/-- A pointwise ordered-bond covariance budget for a genuine
orthogonal projection. In a Hilbert application (a) is the full
Gram matrix, (b) its retained block, and (a-b) the Gram matrix
of orthogonal tails. Only their empirical diagonal energies occur. -/
theorem residual_gram_budget (a b c d : Bond n→ℝ) (r s : Fin n→ℝ)
    (ha : ∀ e,|c e|≤1) (hb : ∀ e,|b e|≤1)
    (hr : ∀ e,|a e-b e|≤r e.1*r e.2)
    (hs : ∀ e,|c e-d e|≤s e.1*s e.2) :
    (∑ e,a e*c e) ≤ (∑ e,b e*d e) +
      (n:ℝ)*((∑ i,r i^2)+(∑ i,s i^2)) := by
  have hR (i j : Fin n) : r i*r j ≤ (r i^2+r j^2)/2 := by
    nlinarith only [sq_nonneg (r i-r j)]
  have hS (i j : Fin n) : s i*s j ≤ (s i^2+s j^2)/2 := by
    nlinarith only [sq_nonneg (s i-s j)]
  have hpoint (e : Bond n) : a e*c e - b e*d e ≤
      (r e.1^2+r e.2^2)/2 + (s e.1^2+s e.2^2)/2 := by
    calc
      a e*c e - b e*d e = (a e-b e)*c e + b e*(c e-d e) := by ring
      _ ≤ |(a e-b e)*c e| + |b e*(c e-d e)| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ r e.1*r e.2+s e.1*s e.2 := by
        simp only [abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ha e)).trans (hr e))
          ((mul_le_of_le_one_left (abs_nonneg _) (hb e)).trans (hs e))
      _ ≤ _ := add_le_add (hR _ _) (hS _ _)
  have q (w : Fin n→ℝ) :
      (∑ e : Bond n,(w e.1^2+w e.2^2)/2) = (n:ℝ)*∑ i,w i^2 := by
    change (∑ e : Fin n×Fin n,(w e.1^2+w e.2^2)/2) = _
    rw [← Finset.sum_div,Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun e _=>hpoint e)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,q r,q s] at h
  linarith only [h]

/-- For the original SK normalization each finite rank has O(n)
coordinate variance cap, with the exact constant β²·rank². -/
theorem projected_variance_scale {I : Type} [Fintype I] (hn : 0<n) (β : ℝ) :
    (2*∑ _ : Bond n,(|β/Real.sqrt (2*n)| *(Fintype.card I:ℝ))^2) =
      β^2*(n:ℝ)*(Fintype.card I:ℝ)^2 := by
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  change (2*∑ _ : Fin n×Fin n,(|β/Real.sqrt (2*n)| *(Fintype.card I:ℝ))^2) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [mul_pow,sq_abs,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.residual_gram_budget
#print axioms SK.ProjectedOverlap.projected_variance_scale
