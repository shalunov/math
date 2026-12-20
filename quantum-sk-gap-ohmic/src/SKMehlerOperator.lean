module

public import SKMehlerL2Action
public import SKMehlerCoherentDense

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

theorem heatAction_congr {Ω t : ℝ} {f g : ℝ → ℝ} (he : f =ᵐ[volume] g) :
    heatAction Ω t f = heatAction Ω t g := by
  funext x
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

private theorem heatAction_add {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    heatAction Ω t (f+g) = heatAction Ω t f + heatAction Ω t g := by
  funext x
  simp only [heatAction,Pi.add_apply,mul_add]
  exact integral_add (kernel_act_integrable hΩ ht hf x) (kernel_act_integrable hΩ ht hg x)

private theorem heatAction_smul (Ω t r : ℝ) (f : ℝ → ℝ) :
    heatAction Ω t (r • f) = r • heatAction Ω t f := by
  funext x
  simp only [heatAction,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (kernel Ω t x _) r _,integral_const_mul]

def scalarHeatApply {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (u : PhysicalL2) : PhysicalL2 :=
  ((kernel_act_l2 hΩ ht (Lp.memLp u)).1).toLp _

theorem scalarHeatApply_ae {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (u : PhysicalL2) :
    scalarHeatApply hΩ ht u =ᵐ[volume] heatAction Ω t u :=
  ((kernel_act_l2 hΩ ht (Lp.memLp u)).1).coeFn_toLp

def scalarHeatLinear {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    PhysicalL2 →ₗ[ℝ] PhysicalL2 where
  toFun := scalarHeatApply hΩ ht
  map_add' u v := by
    apply Lp.ext
    have hu := scalarHeatApply_ae hΩ ht u
    have hv := scalarHeatApply_ae hΩ ht v
    have hur := scalarHeatApply_ae hΩ ht (u+v)
    have hAdd : heatAction Ω t (⇑(u+v)) = heatAction Ω t ((⇑u)+(⇑v)) :=
      heatAction_congr (Lp.coeFn_add u v)
    rw [hAdd,heatAction_add hΩ ht (Lp.memLp u) (Lp.memLp v)] at hur
    exact hur.trans ((hu.add hv).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' r u := by
    apply Lp.ext
    have hu := scalarHeatApply_ae hΩ ht u
    have hur := scalarHeatApply_ae hΩ ht (r • u)
    have hMul : heatAction Ω t (⇑(r • u)) = heatAction Ω t (r • (⇑u)) :=
      heatAction_congr (Lp.coeFn_smul r u)
    rw [hMul,heatAction_smul] at hur
    exact hur.trans ((hu.const_smul r).symm.trans (Lp.coeFn_smul _ _).symm)

private theorem norm_sq_physicalLp (u : PhysicalL2) :
    ‖u‖^2 = ∫ x, u x ^ 2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪u x,u x⟫_ℝ = (u x)^2
    rw [Real.inner_apply,pow_two]

theorem scalarHeat_norm {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (u : PhysicalL2) :
    ‖scalarHeatLinear hΩ ht u‖ ≤ Real.sqrt ((2*Real.sinh (Ω*(t+t)/2))⁻¹) * ‖u‖ := by
  have he : ‖scalarHeatLinear hΩ ht u‖^2 = ∫ x, heatAction Ω t u x ^ 2 := by
    rw [norm_sq_physicalLp]
    apply integral_congr_ae
    filter_upwards [scalarHeatApply_ae hΩ ht u] with x hx
    exact congrArg (fun y : ℝ => y^2) hx
  have hB := (kernel_act_l2 hΩ ht (Lp.memLp u)).2
  rw [←he,←norm_sq_physicalLp] at hB
  have hP : 0 < Real.sinh (Ω*(t+t)/2) := Real.sinh_pos_iff.mpr (by positivity)
  have hZ : 0 ≤ (2*Real.sinh (Ω*(t+t)/2))⁻¹ := by positivity
  have h₀ := Real.sqrt_le_sqrt hB
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hZ, Real.sqrt_sq (norm_nonneg _)] at h₀

/-- The actual continuum scalar heat kernel as a genuine bounded operator
on the physical real Lebesgue Hilbert space. -/
def scalarHeatOp {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) : PhysicalL2 →L[ℝ] PhysicalL2 :=
  (scalarHeatLinear hΩ ht).mkContinuous (Real.sqrt ((2*Real.sinh (Ω*(t+t)/2))⁻¹))
    (scalarHeat_norm hΩ ht)

theorem scalarHeatOp_ae {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (u : PhysicalL2) :
    scalarHeatOp hΩ ht u =ᵐ[volume] heatAction Ω t u := scalarHeatApply_ae hΩ ht u

/-- Exact heat action on the dense physical Hilbert family with zero-point
factor retained rather than absorbed into a spectral convention. -/
theorem scalarHeatOp_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (z : ℝ) :
    scalarHeatOp hΩ ht (coherentLp Ω hΩ z) =
      Real.exp (-(Ω*t)/2) • coherentLp Ω hΩ (Real.exp (-(Ω*t))*z) := by
  apply Lp.ext
  have h := scalarHeatOp_ae hΩ ht (coherentLp Ω hΩ z)
  rw [heatAction_congr (coherentLp_ae Ω hΩ z)] at h
  have h0 (x : ℝ) := kernel_coherentTest hΩ ht x z
  have h1 := (Lp.coeFn_smul (Real.exp (-(Ω*t)/2))
    (coherentLp Ω hΩ (Real.exp (-(Ω*t))*z))).trans
    ((coherentLp_ae Ω hΩ (Real.exp (-(Ω*t))*z)).const_smul _)
  filter_upwards [h,h1] with x hx hy
  rw [hx,hy]
  exact h0 x

#print axioms scalarHeatOp_ae
#print axioms scalarHeatOp_coherent

end SK.PhysicalRenewal.Mehl
