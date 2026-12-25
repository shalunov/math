module
public import IU1183HilbertDensity
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

namespace Shift
variable {I : Type u} {J : Type v}

theorem summable_sq (x : ℓ²(I,ℝ)) : Summable fun i => ‖x i‖ ^ (2:ℕ) := by
  simpa using (lp.memℓp x).summable (by norm_num)

theorem norm_sq (x : ℓ²(I,ℝ)) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) x

theorem mem_of_sq (x : I → ℝ) (h : Summable fun i => ‖x i‖ ^ (2:ℕ)) :
    Memℓp x 2 := by
  apply memℓp_gen
  simpa using h

def restrict (e : J → I) (he : Injective e) : ℓ²(I,ℝ) →ₗ[ℝ] ℓ²(J,ℝ) where
  toFun x := ⟨x ∘ e,mem_of_sq _ ((summable_sq x).comp_injective he)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_norm (e : J ≃ I) (x : ℓ²(I,ℝ)) :
    ‖restrict e e.injective x‖ = ‖x‖ := by
  have h : ‖restrict e e.injective x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq,norm_sq]
    exact e.tsum_eq fun i => ‖x i‖ ^ 2
  nlinarith [norm_nonneg (restrict e e.injective x),norm_nonneg x]
end Shift

/-- Relabel the coordinates of the real Hilbert model. -/
def l2_reindex_iso {I : Type u} {J : Type v} (e : I ≃ J) : ℓ²(I,ℝ) ≃ₗᵢ[ℝ] ℓ²(J,ℝ) where
  toFun := Shift.restrict e.symm e.symm.injective
  invFun := Shift.restrict e e.injective
  left_inv x := by
    apply lp.ext
    funext i
    exact congrArg (fun j => x j) (e.symm_apply_apply i)
  right_inv x := by
    apply lp.ext
    funext i
    exact congrArg (fun j => x j) (e.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := Shift.restrict_norm e.symm

def l2_reindex {I : Type u} {J : Type v} (e : I ≃ J) : ℓ²(I,ℝ) ≃ₜ ℓ²(J,ℝ) :=
  (l2_reindex_iso e).toHomeomorph

#print axioms l2_reindex
#print axioms l2_reindex_iso
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

