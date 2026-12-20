module

public import SKSeparablePhysicalKernel

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {w : X→ℝ} (hW : ∀x,0≤w x) (hM : Measurable w) (hL : MemLp w 2 μ)

include hW hM hL in
omit [SFinite μ] in
private theorem action_composition_integrable (k l : BoundedPhysicalKernel w)
    (u : Lp ℝ 2 μ) (x : X) :
    Integrable (fun p : X×X => k.value x p.1*l.value p.1 p.2*u p.2) (μ.prod μ) := by
  have hk : Measurable (fun p : X×X => k.value x p.1) :=
    k.jointly.comp (measurable_const.prodMk measurable_fst)
  have hm : AEStronglyMeasurable (fun p : X×X => k.value x p.1*l.value p.1 p.2*u p.2) (μ.prod μ) :=
    (hk.mul l.jointly).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).comp_snd
  have hq := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hL
  have hp := hL.integrable_mul (Lp.memLp u).norm
  let C := k.bound*l.bound*w x
  have hQ : Integrable (fun p : X×X => C*(w p.1^2*(w p.2*‖u p.2‖))) (μ.prod μ) :=
    (hq.mul_prod hp).const_mul C
  refine hQ.mono' hm (ae_of_all _ fun p => ?_)
  change ‖k.value x p.1*l.value p.1 p.2*u p.2‖ ≤ C*(w p.1^2*(w p.2*‖u p.2‖))
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ (k.bound*w x*w p.1)*(l.bound*w p.1*w p.2)*‖u p.2‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (k.dom x p.1) (l.dom p.1 p.2) (abs_nonneg _)
        (mul_nonneg (mul_nonneg k.nonneg (hW x)) (hW p.1))
    _ = _ := by unfold C; ring

/-- Composition of dominated real-space kernels is literally composition
of their genuine bounded L² operators. Absolute Fubini, not a
finite-dimensional trace convention, validates the middle integral. -/
theorem physical_operator_comp (k l : BoundedPhysicalKernel w) :
    ((comp hW hM hL k l).toPhysical hM hL).operator =
      ((k.toPhysical hM hL).operator).comp (l.toPhysical hM hL).operator := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  let K := k.toPhysical hM hL
  let L := l.toPhysical hM hL
  let KL := (comp hW hM hL k l).toPhysical hM hL
  have hact : K.action (L.operator u)=K.action (L.action u) := K.action_congr (L.operator_ae u)
  filter_upwards [KL.operator_ae u,K.operator_ae (L.operator u)] with x hx hy
  change KL.operator u x=K.operator (L.operator u) x
  rw [hx,hy,hact]
  change (∫ z,(∫ y,k.value x y*l.value y z ∂μ)*u z ∂μ) =
      ∫ y,k.value x y*(∫ z,l.value y z*u z ∂μ) ∂μ
  have hi := integral_integral_swap (μ:=μ) (ν:=μ)
    (f:=fun y z => k.value x y*l.value y z*u z)
    (action_composition_integrable hW hM hL k l u x)
  calc
    _ = ∫ z, ∫ y,k.value x y*l.value y z*u z ∂μ ∂μ := by simp_rw [←integral_mul_const]
    _ = ∫ y, ∫ z,k.value x y*l.value y z*u z ∂μ ∂μ := hi.symm
    _ = _ := by simp_rw [←integral_const_mul,mul_assoc]


#print axioms physical_operator_comp
end SK.PhysicalRenewal.Mehl.BoundedPhysicalKernel
