module

public import SKPhysicalL2Kernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A physical kernel dominated by one explicit square-integrable
separable weight. This keeps every endpoint defined and enough absolute
integrability for actual matrix-kernel composition. -/
structure BoundedPhysicalKernel (w : X→ℝ) where
  value : X → X → ℝ
  jointly : Measurable (fun p : X×X => value p.1 p.2)
  bound : ℝ
  nonneg : 0≤bound
  dom : ∀ x y, |value x y|≤bound*w x*w y

namespace BoundedPhysicalKernel
variable {w : X→ℝ} (hW : ∀x,0≤w x) (hM : Measurable w) (hL : MemLp w 2 μ)

private theorem K_meas_l (k : BoundedPhysicalKernel w) (x : X) :
    Measurable (k.value x) := k.jointly.comp (measurable_const.prodMk measurable_id)

include hL in
theorem K_row_integrable (k : BoundedPhysicalKernel w) (x : X) :
    MemLp (k.value x) 2 μ := by
  apply (hL.const_mul (k.bound*w x)).mono' (K_meas_l k x).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    change ‖k.value x y‖≤k.bound*w x*w y
    exact k.dom x y

/-- Actual Hilbert kernel from the weight envelope. -/
def toPhysical (k : BoundedPhysicalKernel w) [SFinite μ] : PhysicalL2Kernel μ where
  K := k.value
  jointly := k.jointly.aestronglyMeasurable
  row := K_row_integrable hL k
  diag := by
    have hws := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hL
    let A := ∫ y,w y ^2 ∂μ
    have ha : 0≤A := integral_nonneg fun _ => sq_nonneg _
    have hJ : AEStronglyMeasurable (fun x => ∫ y,k.value x y ^2 ∂μ) μ :=
      (k.jointly.aestronglyMeasurable.pow 2).integral_prod_right'
    apply (hws.const_mul (k.bound^2*A)).mono' hJ
    exact ae_of_all _ fun x => by
      change ‖∫ y,k.value x y ^2 ∂μ‖≤k.bound^2*A*w x^2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      have hI := (memLp_two_iff_integrable_sq (K_meas_l k x).aestronglyMeasurable).mp (K_row_integrable hL k x)
      calc
        _ ≤ ∫ y,(k.bound*w x)^2*w y^2 ∂μ := integral_mono hI (hws.const_mul _) fun y => by
          have hh := pow_le_pow_left₀ (abs_nonneg _) (k.dom x y) 2
          simpa only [sq_abs,mul_pow] using hh
        _ = _ := by rw [integral_const_mul]; unfold A; ring

/-- Kernel composition is the actual integral in the middle physical
coordinate. Every pair of retained endpoints is typed, and the same
separable weight dominates the result. -/
def comp (k l : BoundedPhysicalKernel w) [SFinite μ] : BoundedPhysicalKernel w where
  value x z := ∫ y,k.value x y*l.value y z ∂μ
  jointly := by
    let f : (X×X)×X→ℝ := fun p => k.value p.1.1 p.2*l.value p.2 p.1.2
    have h : Measurable f := (k.jointly.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (l.jointly.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  bound := k.bound*l.bound*(∫ y,w y^2 ∂μ)
  nonneg := mul_nonneg (mul_nonneg k.nonneg l.nonneg) (integral_nonneg fun _ => sq_nonneg _)
  dom := by
    intro x z
    let C := k.bound*l.bound*w x*w z
    have hws := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hL
    have hm : Measurable (fun y => k.value x y*l.value y z) :=
      (K_meas_l k x).mul (l.jointly.comp (measurable_id.prodMk measurable_const))
    have hB (y : X) : ‖k.value x y*l.value y z‖≤C*w y^2 := by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      calc
        _ ≤ (k.bound*w x*w y)*(l.bound*w y*w z) :=
          mul_le_mul (k.dom x y) (l.dom y z) (abs_nonneg _) (mul_nonneg (mul_nonneg k.nonneg (hW x)) (hW y))
        _ = _ := by unfold C; ring
    have hI : Integrable (fun y => k.value x y*l.value y z) μ :=
      (hws.const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ hB)
    rw [←Real.norm_eq_abs]
    calc
      _ ≤ ∫ y, ‖k.value x y*l.value y z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, C*w y^2 ∂μ := integral_mono hI.norm (hws.const_mul C) hB
      _ = _ := by rw [integral_const_mul]; unfold C; ring

#print axioms BoundedPhysicalKernel.toPhysical
#print axioms BoundedPhysicalKernel.comp
end BoundedPhysicalKernel
end SK.PhysicalRenewal.Mehl
