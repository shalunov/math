module
public import IU1183ShiftReindex
public import Mathlib.Geometry.Manifold.Instances.Sphere
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped lp ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
set_option maxHeartbeats 1200000
universe u
variable {I : Type u} (e : ℕ ↪ I)

open Metric
open scoped InnerProductSpace RealInnerProductSpace

def pole (I : Type u) : ℓ²(Option I,ℝ) := lp.single 2 none 1

theorem pole_norm (I : Type u) : ‖pole I‖ = 1 := by
  rw [pole,lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)),norm_one]

theorem ortho_zero (x : ℓ²(Option I,ℝ)) : x ∈ (ℝ ∙ pole I)ᗮ ↔ x none = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,pole,lp.inner_single_left,
    Real.inner_apply,one_mul]

def hyperplane (I : Type u) : (ℝ ∙ pole I)ᗮ ≃ₗᵢ[ℝ] ℓ²(I,ℝ) where
  toFun x := Shift.restrict some (Option.some_injective I) x.val
  invFun y := by
    let z : Option I → ℝ := fun j => j.elim 0 (fun i => y i)
    have hm : Memℓp z 2 := by
      apply Shift.mem_of_sq
      apply ((Option.some_injective I).summable_iff ?_).mp
      · exact Shift.summable_sq y
      · rintro (_|i) h
        · change ‖(0:ℝ)‖ ^ 2 = 0
          norm_num
        · exact (h ⟨i,rfl⟩).elim
    exact ⟨⟨z,hm⟩,(ortho_zero _).mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply lp.ext
    funext i
    cases i with
    | none => exact ((ortho_zero x.val).mp x.property).symm
    | some i => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖Shift.restrict some (Option.some_injective I) x.val‖ = ‖x.val‖
    have h : ‖Shift.restrict some (Option.some_injective I) x.val‖ ^ 2 = ‖x.val‖ ^ 2 := by
      rw [Shift.norm_sq,Shift.norm_sq]
      apply (Option.some_injective I).tsum_eq (f := fun i => ‖x.val i‖ ^ 2)
      rintro (_|i) hs
      · exact (hs (by simp [(ortho_zero x.val).mp x.property])).elim
      · exact ⟨i,rfl⟩
    nlinarith [norm_nonneg (Shift.restrict some (Option.some_injective I) x.val),norm_nonneg x.val]

#print axioms hyperplane
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.SphereChart
end
