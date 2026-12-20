module

public import SKMehlerL2Action
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

/-- Basis trace from the physical-space Hilbert–Schmidt kernel, by Parseval
on each actual row and Tonelli for the nonnegative diagonal weights. The
basis may be the coupled real energy frame; no spectral substitution is used
here. -/
theorem spatial_parseval_trace {I X : Type*} [Countable I] [MeasurableSpace X]
    (μ : Measure X) (b : HilbertBasis I ℝ (Lp ℝ 2 μ)) (K : X → X → ℝ)
    (hK : ∀ x, MemLp (K x) 2 μ)
    (hm : ∀ i, AEStronglyMeasurable (fun x => ∫ y, K x y * b i y ∂μ) μ) :
    (∑' i, ∫⁻ x, ENNReal.ofReal ((∫ y, K x y * b i y ∂μ)^2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (∫ y, K x y ^ 2 ∂μ) ∂μ := by
  have hm' (i : I) : AEMeasurable (fun x => ENNReal.ofReal ((∫ y, K x y * b i y ∂μ)^2)) μ :=
    ((hm i).pow 2).aemeasurable.ennreal_ofReal
  rw [← lintegral_tsum hm']
  apply lintegral_congr
  intro x
  let u : Lp ℝ 2 μ := (hK x).toLp (K x)
  have hcoe : (u : X → ℝ) =ᵐ[μ] K x := (hK x).coeFn_toLp
  have hrow (i : I) : (∫ y, K x y * b i y ∂μ) = ⟪u,b i⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoe] with y hy
    rw [Real.inner_apply,hy]
  have ha (i : I) : (∫ y, K x y * b i y ∂μ)^2 = ⟪u,b i⟫_ℝ * ⟪b i,u⟫_ℝ := by
    rw [hrow,pow_two,real_inner_comm (b i) u]
  have hs : ⟪u,u⟫_ℝ = ∫ y, K x y ^ 2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoe] with y hy
    rw [Real.inner_apply,hy,pow_two]
  have hn (i : I) : 0 ≤ ⟪u,b i⟫_ℝ * ⟪b i,u⟫_ℝ := ha i ▸ sq_nonneg _
  simp_rw [ha]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn (b.summable_inner_mul_inner u u),
    b.tsum_inner_mul_inner,hs]

/-- The physical harmonic heat operator at time t has exactly the abstract
basis-summed squared action equal to the trace at time 2t. This is an
unconditional trace identification for the scalar kernel, independent of
the basis chosen. -/
theorem kernel_parseval_trace {I : Type*} [Countable I]
    (b : HilbertBasis I ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    (∑' i, ∫⁻ x, ENNReal.ofReal ((heatAction Ω t (b i) x)^2)) =
      ENNReal.ofReal ((2*Real.sinh (Ω*(t+t)/2))⁻¹) := by
  change (∑' i, ∫⁻ x, ENNReal.ofReal ((∫ y, kernel Ω t x y * b i y)^2)) = _
  rw [spatial_parseval_trace volume b (kernel Ω t) (kernel_row_memLp hΩ ht)
    (fun i => (kernel_act_l2 hΩ ht (Lp.memLp (b i))).1.aestronglyMeasurable)]
  simp_rw [kernel_sq_row hΩ ht]
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_diag_integrable hΩ (add_pos ht ht))
    (ae_of_all _ fun x => (kernel_pos hΩ (add_pos ht ht) x x).le),
    kernel_trace hΩ (add_pos ht ht)]

/-- Exact trace gluing at total physical β = 2t, when the actual half-time
kernel is matched to the energy frame of the physical Hamiltonian. This
retains the unshifted E and derives the absolutely bounded thermal weights,
rather than silently postulating trace convergence. -/
theorem spatial_eigenframe_trace {I X : Type*} [Countable I] [MeasurableSpace X]
    (μ : Measure X) (b : HilbertBasis I ℝ (Lp ℝ 2 μ)) (K : X → X → ℝ)
    (t : ℝ) (E : I → ℝ) (hK : ∀ x, MemLp (K x) 2 μ)
    (hm : ∀ i, AEStronglyMeasurable (fun x => ∫ y, K x y * b i y ∂μ) μ)
    (ha : ∀ i, (fun x => ∫ y, K x y * b i y ∂μ) =ᵐ[μ]
        fun x => Real.exp (-t*E i) * b i x) :
    (∑' i, ENNReal.ofReal (Real.exp (-(t+t)*E i))) =
      ∫⁻ x, ENNReal.ofReal (∫ y, K x y ^ 2 ∂μ) ∂μ := by
  rw [← spatial_parseval_trace μ b K hK hm]
  congr 1
  funext i
  symm
  let c := Real.exp (-t*E i)
  have hs : (∫ x, (b i x)^2 ∂μ) = 1 := by
    have h := b.orthonormal.norm_eq_one i
    calc
      _ = ⟪b i,b i⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change (b i x)^2 = ⟪b i x,b i x⟫_ℝ
          rw [Real.inner_apply,pow_two]
      _ = 1 := by rw [real_inner_self_eq_norm_sq,h,one_pow]
  have hi := (((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (b i))).mp
    (Lp.memLp (b i))).const_mul (c^2))
  calc
    _ = ENNReal.ofReal (c^2 * (∫ x, (b i x)^2 ∂μ)) := by
      rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply lintegral_congr_ae
      filter_upwards [ha i] with x hx
      change ENNReal.ofReal ((∫ y, K x y * b i y ∂μ)^2) =
        ENNReal.ofReal (c^2 * b i x ^ 2)
      rw [hx,mul_pow]
    _ = _ := by rw [hs,mul_one]; congr 1; unfold c; rw [pow_two,←Real.exp_add]; congr 1; ring

#print axioms spatial_parseval_trace
#print axioms kernel_parseval_trace
#print axioms spatial_eigenframe_trace

end SK.PhysicalRenewal.Mehl
