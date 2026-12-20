module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

namespace SK.PhysicalRenewal.Mehl

variable {X : Type*} [MeasurableSpace X]

/-- A physical, square-integrable spatial kernel with every row typed as a
genuine real L² state, and its actual jointly measurable density. -/
structure PhysicalL2Kernel (μ : Measure X) where
  K : X → X → ℝ
  row : ∀ x, MemLp (K x) 2 μ
  jointly : AEStronglyMeasurable (fun z : X×X => K z.1 z.2) (μ.prod μ)
  diag : Integrable (fun x => ∫ y, K x y ^ 2 ∂μ) μ

namespace PhysicalL2Kernel

variable {μ : Measure X} [SFinite μ]

def action (k : PhysicalL2Kernel μ) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, k.K x y * u y ∂μ

omit [SFinite μ] in
theorem action_congr (k : PhysicalL2Kernel μ) {u v : X→ℝ} (h : u =ᵐ[μ] v) :
    k.action u = k.action v := by
  funext x
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

omit [SFinite μ] in
theorem row_action_integrable (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) (x : X) :
    Integrable (fun y => k.K x y * u y) μ := (k.row x).integrable_mul (Lp.memLp u)

private theorem action_aesm (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) :
    AEStronglyMeasurable (k.action u) μ := by
  have h : AEStronglyMeasurable (fun z : X×X => k.K z.1 z.2 * u z.2) (μ.prod μ) :=
    k.jointly.mul (Lp.aestronglyMeasurable u).comp_snd
  exact h.integral_prod_right'

omit [SFinite μ] in
private theorem norm_sq_eq_integral (u : Lp ℝ 2 μ) :
    ‖u‖^2 = ∫ x, u x ^ 2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪u x,u x⟫_ℝ = (u x)^2
    rw [Real.inner_apply,pow_two]

omit [SFinite μ] in
theorem action_pointwise_bound (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) (x : X) :
    (k.action u x)^2 ≤ (∫ y, k.K x y ^ 2 ∂μ)*‖u‖^2 := by
  let v := (k.row x).toLp (k.K x)
  have h := (k.row x).coeFn_toLp
  have h₁ : k.action u x = ⟪v,u⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [Real.inner_apply,hy]
  have h₂ : ‖v‖^2 = ∫ y, k.K x y ^ 2 ∂μ := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  rw [h₁,←h₂,←mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v u) (2:ℕ)
  rwa [sq_abs] at hh

theorem action_memLp (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) : MemLp (k.action u) 2 μ := by
  have hc := k.action_aesm u
  apply (memLp_two_iff_integrable_sq hc).mpr
  apply (k.diag.mul_const (‖u‖^2)).mono' (hc.pow 2)
  exact ae_of_all _ fun x => by
    change ‖k.action u x ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact k.action_pointwise_bound u x

def actionLp (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (k.action_memLp u).toLp _

private theorem actionLp_ae (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) :
    k.actionLp u =ᵐ[μ] k.action u := (k.action_memLp u).coeFn_toLp

def linearAction (k : PhysicalL2Kernel μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := k.actionLp
  map_add' u v := by
    have h := k.actionLp_ae (u+v)
    have h1 := k.action_congr (Lp.coeFn_add u v)
    rw [h1] at h
    have h2 : k.action ((⇑u)+(⇑v)) = k.action u + k.action v := by
      funext x
      simp only [action,Pi.add_apply,mul_add]
      exact integral_add (k.row_action_integrable u x) (k.row_action_integrable v x)
    rw [h2] at h
    exact Lp.ext (h.trans (((k.actionLp_ae u).add (k.actionLp_ae v)).symm.trans
      (Lp.coeFn_add _ _).symm))
  map_smul' r u := by
    have h := k.actionLp_ae (r • u)
    have h1 := k.action_congr (Lp.coeFn_smul r u)
    rw [h1] at h
    have h2 : k.action (r • ⇑u) = r • k.action u := by
      funext x
      simp only [action,Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (k.K x _) r _,integral_const_mul]
    rw [h2] at h
    exact Lp.ext (h.trans (((k.actionLp_ae u).const_smul r).symm.trans (Lp.coeFn_smul _ _).symm))

theorem linearAction_norm (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) :
    ‖k.linearAction u‖ ≤ Real.sqrt (∫ x, ∫ y, k.K x y ^ 2 ∂μ ∂μ)*‖u‖ := by
  have hc := (memLp_two_iff_integrable_sq (k.action_aesm u)).mp (k.action_memLp u)
  have hb := integral_mono hc (k.diag.mul_const (‖u‖^2)) (k.action_pointwise_bound u)
  rw [integral_mul_const] at hb
  have he : (∫ x, (k.action u x)^2 ∂μ) = ‖k.linearAction u‖^2 := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [k.actionLp_ae u] with x hx
    exact (congrArg (fun v : ℝ => v^2) hx).symm
  rw [he] at hb
  have h := Real.sqrt_le_sqrt hb
  have hp : 0 ≤ ∫ x, ∫ y, k.K x y ^ 2 ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hp,Real.sqrt_sq (norm_nonneg _)] at h

/-- The genuine bounded Hilbert operator defined by the physical kernel. -/
def operator (k : PhysicalL2Kernel μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  k.linearAction.mkContinuous _ k.linearAction_norm

theorem operator_ae (k : PhysicalL2Kernel μ) (u : Lp ℝ 2 μ) :
    k.operator u =ᵐ[μ] k.action u := k.actionLp_ae u

end PhysicalL2Kernel

#print axioms PhysicalL2Kernel.operator_ae

end SK.PhysicalRenewal.Mehl
