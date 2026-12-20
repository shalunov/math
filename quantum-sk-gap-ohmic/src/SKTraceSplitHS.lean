module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section


noncomputable section
open scoped InnerProductSpace InnerProduct ENNReal

namespace SK.PhysicalRenewal.Mehl

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Squared Hilbert–Schmidt mass in the declared real Hilbert basis. Its
values remain in ENNReal, so finiteness is not assumed by the definition. -/
def hsMass (b : HilbertBasis I ℝ E) (S : E →L[ℝ] E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖S (b i)‖^2)

omit [CompleteSpace E] in
private theorem inner_coeff_mass (b : HilbertBasis I ℝ E) (u : E) :
    (∑' i, ENNReal.ofReal (⟪u,b i⟫_ℝ^2)) = ENNReal.ofReal (‖u‖^2) := by
  have he (i : I) : ⟪u,b i⟫_ℝ^2 = ⟪u,b i⟫_ℝ * ⟪b i,u⟫_ℝ := by
    rw [pow_two,real_inner_comm (b i) u]
  have hn (i : I) : 0 ≤ ⟪u,b i⟫_ℝ * ⟪b i,u⟫_ℝ := he i ▸ sq_nonneg _
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn (b.summable_inner_mul_inner u u),
    b.tsum_inner_mul_inner, real_inner_self_eq_norm_sq]

theorem hsMass_adjoint (b : HilbertBasis I ℝ E) (S : E →L[ℝ] E) :
    hsMass b (ContinuousLinearMap.adjoint S) = hsMass b S := by
  classical
  calc
    _ = ∑' i, ∑' j, ENNReal.ofReal (⟪(ContinuousLinearMap.adjoint S) (b i),b j⟫_ℝ^2) := by
      unfold hsMass
      exact tsum_congr fun i => (inner_coeff_mass b ((ContinuousLinearMap.adjoint S) (b i))).symm
    _ = ∑' j, ∑' i, ENNReal.ofReal (⟪S (b j),b i⟫_ℝ^2) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun j => tsum_congr fun i => by
        rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm (b i) (S (b j))]
    _ = _ := by
      unfold hsMass
      exact tsum_congr fun j => inner_coeff_mass b (S (b j))

omit [CompleteSpace E] in
theorem hsMass_comp_left (b : HilbertBasis I ℝ E) (A S : E →L[ℝ] E) :
    hsMass b (A ∘L S) ≤ ENNReal.ofReal (‖A‖^2) * hsMass b S := by
  unfold hsMass
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg ‖A‖),←mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (S (b i))) 2

theorem hsMass_comp_right (b : HilbertBasis I ℝ E) (S B : E →L[ℝ] E) :
    hsMass b (S ∘L B) ≤ ENNReal.ofReal (‖B‖^2) * hsMass b S := by
  rw [← hsMass_adjoint b (S ∘L B), ContinuousLinearMap.adjoint_comp]
  have h := hsMass_comp_left b (ContinuousLinearMap.adjoint B) (ContinuousLinearMap.adjoint S)
  rwa [hsMass_adjoint, ContinuousLinearMap.adjoint.norm_map] at h

/-- The absolute diagonal of a full word is controlled by one split
Hilbert–Schmidt interval and the surrounding bounded factors, with no
Schatten infrastructure and no trace cyclicity assumption. This form
deliberately uses a sum of two squared norms, enough for the uniform
calendar estimate after the explicit Γ powers have been factored out. -/
theorem split_trace_absolute (b : HilbertBasis I ℝ E) (A S B : E →L[ℝ] E) :
    (∑' i, ENNReal.ofReal |⟪b i,A ((ContinuousLinearMap.adjoint S) (S (B (b i))))⟫_ℝ|) ≤
      ENNReal.ofReal (‖A‖^2 + ‖B‖^2) * hsMass b S := by
  have hpt (i : I) : |⟪b i,A ((ContinuousLinearMap.adjoint S) (S (B (b i))))⟫_ℝ| ≤
      ‖S ((ContinuousLinearMap.adjoint A) (b i))‖^2 + ‖S (B (b i))‖^2 := by
    rw [← A.adjoint_inner_left, S.adjoint_inner_right]
    have hx := abs_real_inner_le_norm (S ((ContinuousLinearMap.adjoint A) (b i))) (S (B (b i)))
    have hn := mul_nonneg (norm_nonneg (S ((ContinuousLinearMap.adjoint A) (b i)))) (norm_nonneg (S (B (b i))))
    nlinarith only [hx,hn,sq_nonneg (‖S ((ContinuousLinearMap.adjoint A) (b i))‖ - ‖S (B (b i))‖)]
  calc
    _ ≤ ∑' i, (ENNReal.ofReal (‖S ((ContinuousLinearMap.adjoint A) (b i))‖^2) + ENNReal.ofReal (‖S (B (b i))‖^2)) :=
      ENNReal.tsum_le_tsum fun i => (ENNReal.ofReal_le_ofReal (hpt i)).trans_eq
        (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _))
    _ = hsMass b (S ∘L (ContinuousLinearMap.adjoint A)) + hsMass b (S ∘L B) := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal (‖A‖^2) * hsMass b S + ENNReal.ofReal (‖B‖^2) * hsMass b S := by
      have hA := hsMass_comp_right b S (ContinuousLinearMap.adjoint A)
      rw [ContinuousLinearMap.adjoint.norm_map] at hA
      exact add_le_add hA (hsMass_comp_right b S B)
    _ = _ := by rw [←add_mul, ←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

#print axioms hsMass_adjoint
#print axioms split_trace_absolute

end SK.PhysicalRenewal.Mehl
