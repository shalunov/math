module
public import SKReflection
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open Finset BigOperators Matrix
open scoped ComplexConjugate Classical
namespace SK

variable {R U W : Type*} [Fintype R] [Fintype U] [Fintype W]

def replicaTensor (v : R→U→W→ℂ) (g : R→U) (j : R→W) : ℂ :=
  ∏ a,v a (g a) (j a)

set_option linter.unusedSectionVars false in
theorem replica_tensor_inner (v : R→U→W→ℂ) (g h : R→U) :
    (∏ a,∑ j,v a (g a) j * star (v a (h a) j)) =
      ∑ j : R→W,replicaTensor v g j * star (replicaTensor v h j) := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro j _
  rw [prod_mul_distrib,replicaTensor,replicaTensor,star_prod]

theorem replica_sum_gram (v : R→U→W→ℂ) (F : (R→U)→ℝ) :
    (∑ g : R→U,∑ h : R→U,(F g : ℂ)*(F h : ℂ)*
      (∏ a,∑ j,v a (g a) j * star (v a (h a) j))) =
      ((∑ j : R→W,‖∑ g : R→U,(F g : ℂ)*replicaTensor v g j‖^2 : ℝ) : ℂ) := by
  simp_rw [replica_tensor_inner]
  let B (g : R→U) (j : R→W) : ℂ := (F g : ℂ)*replicaTensor v g j
  calc
    _ = ∑ g : R→U,∑ h : R→U,∑ j : R→W,B g j*star (B h j) := by
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro h _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp [B,star_mul]
      ring
    _ = ∑ j : R→W,∑ g : R→U,∑ h : R→U,B g j*star (B h j) := by
      calc
        _ = ∑ g : R→U,∑ j : R→W,∑ h : R→U,B g j*star (B h j) := by
          apply sum_congr rfl
          intro g _
          exact sum_comm
        _ = _ := sum_comm
    _ = _ := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro j _
      simp_rw [← mul_sum,← star_sum]
      rw [← sum_mul]
      simpa [B,Complex.star_def] using Complex.mul_conj' (∑ g : R→U,B g j)

end SK
end
end
#print axioms SK.replica_tensor_inner
#print axioms SK.replica_sum_gram
