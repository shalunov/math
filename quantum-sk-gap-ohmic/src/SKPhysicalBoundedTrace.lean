module

public import SKPhysicalBoundedComposition
public import SKPhysicalKernelPairTrace

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {w : X→ℝ} (hW : ∀x,0≤w x) (hM : Measurable w) (hL : MemLp w 2 μ)

def transpose (k : BoundedPhysicalKernel w) : BoundedPhysicalKernel w where
  value x y := k.value y x
  jointly := k.jointly.comp measurable_swap
  bound := k.bound
  nonneg := k.nonneg
  dom := fun x y => by simpa only [mul_assoc,mul_comm (w y) (w x)] using k.dom y x

include hL in
omit [SFinite μ] in
private theorem physical_pair_integrable (k : BoundedPhysicalKernel w) (u v : Lp ℝ 2 μ) :
    Integrable (fun p : X×X => u p.1*k.value p.1 p.2*v p.2) (μ.prod μ) := by
  have hu := hL.integrable_mul (Lp.memLp u).norm
  have hv := hL.integrable_mul (Lp.memLp v).norm
  have hdom : Integrable (fun p : X×X => k.bound*((w p.1*‖u p.1‖)*(w p.2*‖v p.2‖)))
      (μ.prod μ) := (hu.mul_prod hv).const_mul k.bound
  have hm : AEStronglyMeasurable (fun p : X×X => u p.1*k.value p.1 p.2*v p.2) (μ.prod μ) :=
    (((Lp.aestronglyMeasurable u).comp_fst).mul k.jointly.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable v).comp_snd
  apply hdom.mono' hm
  exact ae_of_all _ fun p => by
    change ‖u p.1*k.value p.1 p.2*v p.2‖ ≤ _
    rw [norm_mul,norm_mul,Real.norm_eq_abs (k.value p.1 p.2)]
    calc
      _ ≤ ‖u p.1‖*(k.bound*w p.1*w p.2)*‖v p.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (k.dom _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

/-- Genuine adjoint is the transpose physical kernel, justified using the
actual two-coordinate absolute integral. -/
theorem physical_operator_adjoint (k : BoundedPhysicalKernel w) :
    ContinuousLinearMap.adjoint (k.toPhysical hM hL).operator =
      ((transpose k).toPhysical hM hL).operator := by
  apply ContinuousLinearMap.ext
  intro u
  apply (dense_univ : Dense (univ : Set (Lp ℝ 2 μ))).eq_of_inner_left ℝ
  intro v _
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  let K := k.toPhysical hM hL
  let T := (transpose k).toPhysical hM hL
  have hK := K.operator_ae v
  have hT := T.operator_ae u
  calc
    _ = ∫ x, u x*(∫ y,k.value x y*v y ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hK] with x hx
      rw [Real.inner_apply]
      change u x*(K.operator v x)=_
      rw [hx]
      rfl
    _ = ∫ x, ∫ y,u x*k.value x y*v y ∂μ ∂μ := by
      simp_rw [←integral_const_mul, mul_assoc]
    _ = ∫ y, ∫ x,u x*k.value x y*v y ∂μ ∂μ :=
      integral_integral_swap (physical_pair_integrable hL k u v)
    _ = ∫ y, ⟪T.operator u y,v y⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hT] with y hy
      rw [Real.inner_apply,hy]
      change (∫ x,u x*k.value x y*v y ∂μ) = (∫ x,k.value x y*u x ∂μ)*v y
      rw [←integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring

/-- Closed physical two-kernel ring trace from the exact signed
Hilbert-basis pairing. Two halves of a split calendar may be passed as
k and l, with the same explicit Gaussian envelope. -/
theorem closed_physical_pair_trace {I : Type*} [Countable I]
    (b : HilbertBasis I ℝ (Lp ℝ 2 μ)) (k l : BoundedPhysicalKernel w) :
    (∑' i,⟪b i,(k.toPhysical hM hL).operator ((l.toPhysical hM hL).operator (b i))⟫_ℝ) =
      ∫ x, ∫ y,k.value y x*l.value x y ∂μ ∂μ := by
  have hh := physical_kernel_pair_trace ((transpose k).toPhysical hM hL) (l.toPhysical hM hL) b
  rw [←physical_operator_adjoint hM hL k] at hh
  simp_rw [ContinuousLinearMap.adjoint_inner_left] at hh
  exact hh

#print axioms physical_operator_adjoint
#print axioms closed_physical_pair_trace
end SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
