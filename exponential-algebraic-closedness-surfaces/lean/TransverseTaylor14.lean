module
public import JointContinuity14
public import FiniteGradient14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 ManyCapture14
variable {p : ℕ}
theorem cube_convex (p : ℕ) : Convex ℝ {v : Space p | cube v} := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioo (0:ℝ) 1 (hx i) (hy i) ha hb hab
theorem op_bound (L : Space p →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀j, |L (SurfaceSigns.axis j)| ≤ M) : ‖L‖ ≤ p*M := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  rw [Real.norm_eq_abs,Slope14.linear_expand]
  calc |∑ i, v i * L (SurfaceSigns.axis i)| ≤ ∑ i, |v i * L (SurfaceSigns.axis i)| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _ : Fin p, ‖v‖*M := by
         apply Finset.sum_le_sum;intro j _
         rw [abs_mul]
         exact mul_le_mul (by simpa using norm_le_pi_norm v j) (h j) (abs_nonneg _) (norm_nonneg _)
       _ = _ := by simp;ring
theorem lip_partials {f : Space p → ℝ} {M : ℝ} (hM : 0≤M) (hd : ∀y,cube y → DifferentiableAt ℝ f y)
    (hB : ∀j y,cube y → |delta j f y| ≤ M) :
    ∀ y,cube y → ∀ z,cube z → dist (f y) (f z) ≤ (p*M)*dist y z := by
  intro y hy z hz
  have hL (v) (hv : cube v) : ‖fderiv ℝ f v‖ ≤ p*M :=
    op_bound _ hM (fun j => by change |SurfaceSigns.part f v j| ≤ M;rw [←delta_eq_part (hd v hv) j];exact hB j v hv)
  simpa only [dist_eq_norm_sub] using (cube_convex p).norm_image_sub_le_of_norm_fderiv_le hd hL hz hy

/-- Uniform Taylor remainder in the leaf variables, with no derivative
in the family parameter used in the bound. -/
theorem taylor_leaf {f : Space p → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd : ∀ y,cube y → DifferentiableAt ℝ f y)
    (dd : ∀ j y, cube y → DifferentiableAt ℝ (delta j f) y)
    (bd : ∀ i j y,cube y → |delta i (delta j f) y| ≤ B) {w v : Space p}
    (hw : cube w) (hv : cube v) :
    |f v-f w- ∑ j,(v j-w j)*delta j f w| ≤ ((p:ℝ)*p*B)*‖v-w‖^2 := by
  let D := {u : Space p | cube u} ∩ closedBall w ‖v-w‖
  have cv : Convex ℝ D := (cube_convex p).inter (convex_closedBall w _)
  have hL (u) (hu : u ∈ D) : ‖fderiv ℝ f u-fderiv ℝ f w‖ ≤ p*(p*B*‖v-w‖) := by
    apply op_bound _ (by positivity)
    intro j
    change |SurfaceSigns.part f u j-SurfaceSigns.part f w j| ≤ _
    rw [←delta_eq_part (hd u hu.1) j,←delta_eq_part (hd w hw) j]
    have hh := lip_partials hB (dd j) (fun i => bd i j) u hu.1 w hw
    exact ((Real.dist_eq ..) ▸ hh).trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have hw' : w ∈ D := ⟨hw,mem_closedBall_self (norm_nonneg _)⟩
  have hv' : v ∈ D := ⟨hv,by simp [mem_closedBall,dist_eq_norm_sub]⟩
  have T := cv.norm_image_sub_le_of_norm_fderiv_le' (fun u hu => hd u hu.1) hL hw' hv'
  rw [Real.norm_eq_abs,Slope14.linear_expand] at T
  simp_rw [Pi.sub_apply, show ∀ j, fderiv ℝ f w (SurfaceSigns.axis j)=delta j f w from
    fun j => (delta_eq_part (hd w hw) j).symm] at T
  exact T.trans_eq (by ring)
end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
