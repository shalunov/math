import IU1077Gap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open MeasureTheory Function Filter
variable {D Ω : Type} [Group D] [MeasurableSpace Ω] {μ : Measure Ω}

structure Dynamics (D : Type) [Group D] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  act : D → Ω → Ω
  mp : ∀ d, MeasurePreserving (act d) μ μ
  one : ∀ x, act 1 x = x
  mul : ∀ d e x, act (d*e) x = act d (act e x)

namespace Dynamics
variable (A : Dynamics D μ)

def op (d : D) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (A.act d⁻¹) (A.mp d⁻¹)

theorem op_ae (d : D) (v : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, A.op d v x = v (A.act d⁻¹ x) :=
  Lp.coeFn_compMeasurePreserving v (A.mp d⁻¹)

theorem op_one (v : Lp ℂ 2 μ) : A.op 1 v = v := by
  apply Lp.ext
  filter_upwards [A.op_ae 1 v] with x hx
  rw [hx,inv_one,A.one]

theorem op_mul (d e : D) (v : Lp ℂ 2 μ) : A.op (d*e) v = A.op d (A.op e v) := by
  apply Lp.ext
  filter_upwards [A.op_ae (d*e) v,A.op_ae d (A.op e v),
    (A.mp d⁻¹).quasiMeasurePreserving.ae (A.op_ae e v)] with x hx hy hz
  rw [hy,hz,hx,mul_inv_rev,A.mul]

def koopman : D →* Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun d := {
    toLinearEquiv := {
      toFun := A.op d
      invFun := A.op d⁻¹
      left_inv := fun v => by rw [← A.op_mul,inv_mul_cancel,A.op_one]
      right_inv := fun v => by rw [← A.op_mul,mul_inv_cancel,A.op_one]
      map_add' := map_add _
      map_smul' := map_smul _ }
    norm_map' := (A.op d).norm_map }
  map_one' := LinearIsometryEquiv.ext A.op_one
  map_mul' d e := LinearIsometryEquiv.ext (A.op_mul d e)

theorem fixed_ae (v : Lp ℂ 2 μ) (hv : ∀ d, A.koopman d v = v) (d : D) :
    ∀ᵐ x ∂μ, v (A.act d x) = v x := by
  have hh : A.op d⁻¹ v = v := hv d⁻¹
  filter_upwards [A.op_ae d⁻¹ v] with x hx
  rw [inv_inv,hh] at hx
  exact hx.symm

end Dynamics
end
end IU1077
