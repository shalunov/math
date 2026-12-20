module

public import SKPhysicalL2Kernel
public import SKMehlerSpatialTrace
public import SKTraceSplitHS

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl
variable {I X : Type*} [Countable I] [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
private theorem physicalL2_sq_integral (u : Lp ℝ 2 μ) :
    ‖u‖^2 = ∫ x, u x^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪u x,u x⟫_ℝ = (u x)^2
    rw [Real.inner_apply,pow_two]

/-- The Hilbert–Schmidt mass used by the exact absolute word trace bound is
the actual spatial row-square mass, not a norm premise. -/
theorem physical_kernel_operator_hsMass (k : PhysicalL2Kernel μ)
    (b : HilbertBasis I ℝ (Lp ℝ 2 μ)) :
    hsMass b k.operator = ENNReal.ofReal (∫ x, ∫ y, k.K x y^2 ∂μ ∂μ) := by
  have hm (i : I) : AEStronglyMeasurable (fun x => ∫ y, k.K x y*b i y ∂μ) μ :=
    (Lp.aestronglyMeasurable (k.operator (b i))).congr (k.operator_ae (b i))
  have hp (i : I) : Integrable (fun x => k.action (b i) x ^2) μ :=
    (memLp_two_iff_integrable_sq (hm i)).mp (k.action_memLp (b i))
  have hs (i : I) : ENNReal.ofReal (‖k.operator (b i)‖^2) =
      ∫⁻ x, ENNReal.ofReal ((∫ y, k.K x y*b i y ∂μ)^2) ∂μ := by
    rw [physicalL2_sq_integral]
    calc
      _ = ENNReal.ofReal (∫ x, k.action (b i) x^2 ∂μ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [k.operator_ae (b i)] with x hx
        rw [hx]
      _ = _ := ofReal_integral_eq_lintegral_ofReal (hp i) (ae_of_all _ fun _ => sq_nonneg _)
  unfold hsMass
  simp_rw [hs]
  rw [spatial_parseval_trace μ b k.K k.row hm]
  symm
  exact ofReal_integral_eq_lintegral_ofReal k.diag
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)

#print axioms physical_kernel_operator_hsMass
end SK.PhysicalRenewal.Mehl
