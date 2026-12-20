module

public import SKPhysicalKernelHS
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

variable {I X : Type*} [Countable I] [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
private theorem L2_real_sq_integral (u : Lp ℝ 2 μ) :
    (∫ x, u x^2 ∂μ)=‖u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (u x)^2=⟪u x,u x⟫_ℝ
    rw [Real.inner_apply,pow_two]

private theorem k_mass_summable (k : PhysicalL2Kernel μ) (b : HilbertBasis I ℝ (Lp ℝ 2 μ)) :
    Summable (fun i => ‖k.operator (b i)‖^2) := by
  have hh : hsMass b k.operator ≠ ⊤ := by
    rw [physical_kernel_operator_hsMass k b]
    exact ENNReal.ofReal_ne_top
  have hs : Summable (fun i => (ENNReal.ofReal (‖k.operator (b i)‖^2)).toReal) :=
    NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hh)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

/-- A mixed Hilbert–Schmidt trace is the actual signed pointwise product of
the physical row densities. This justifies the occupied-basis/real-space
trace interchange after splitting an ordered word into its two kernels. -/
theorem physical_kernel_pair_trace (k l : PhysicalL2Kernel μ) (b : HilbertBasis I ℝ (Lp ℝ 2 μ)) :
    (∑' i, ⟪k.operator (b i),l.operator (b i)⟫_ℝ) =
      ∫ x, ∫ y, k.K x y*l.K x y ∂μ ∂μ := by
  let F (i : I) (x : X) := k.operator (b i) x*l.operator (b i) x
  have hInt (i : I) : Integrable (F i) μ :=
    (Lp.memLp (k.operator (b i))).integrable_mul (Lp.memLp (l.operator (b i)))
  have hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
      ((k_mass_summable k b).add (k_mass_summable l b))
    let u := k.operator (b i)
    let v := l.operator (b i)
    have hu := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have hv := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    have h : (∫ x, ‖F i x‖ ∂μ) ≤ ∫ x, (u x)^2+(v x)^2 ∂μ := by
      apply integral_mono (hInt i).norm (hu.add hv)
      intro x
      change ‖u x*v x‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      change |u x| * |v x| ≤ (u x)^2+(v x)^2
      nlinarith only [sq_nonneg (|u x|-|v x|),sq_abs (u x),sq_abs (v x),mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x))]
    calc
      _ ≤ _ := h
      _ = _ := by
        rw [integral_add hu hv,L2_real_sq_integral,L2_real_sq_integral]
  have hL (i : I) : ⟪k.operator (b i),l.operator (b i)⟫_ℝ = ∫ x, F i x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪k.operator (b i) x,l.operator (b i) x⟫_ℝ = _
      rw [Real.inner_apply]
  simp_rw [hL]
  rw [integral_tsum_of_summable_integral_norm hInt hs]
  have hak : ∀ᵐ x ∂μ, ∀ i, k.operator (b i) x=k.action (b i) x :=
    ae_all_iff.mpr (fun i => k.operator_ae (b i))
  have hal : ∀ᵐ x ∂μ, ∀ i, l.operator (b i) x=l.action (b i) x :=
    ae_all_iff.mpr (fun i => l.operator_ae (b i))
  apply integral_congr_ae
  filter_upwards [hak,hal] with x hx hy
  let u : Lp ℝ 2 μ := (k.row x).toLp _
  let v : Lp ℝ 2 μ := (l.row x).toLp _
  have hu : (u:X→ℝ)=ᵐ[μ] k.K x := (k.row x).coeFn_toLp
  have hv : (v:X→ℝ)=ᵐ[μ] l.K x := (l.row x).coeFn_toLp
  have hka (i : I) : k.action (b i) x=⟪u,b i⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with y hj
    rw [Real.inner_apply,hj]
  have hla (i : I) : l.action (b i) x=⟪b i,v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with y hj
    rw [Real.inner_apply,hj,mul_comm]
  have hF (i : I) : F i x = ⟪u,b i⟫_ℝ*⟪b i,v⟫_ℝ := by
    unfold F
    rw [hx,hy,hka,hla]
  simp_rw [hF]
  rw [b.tsum_inner_mul_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with y hux hvx
  rw [Real.inner_apply,hux,hvx]

#print axioms physical_kernel_pair_trace
end SK.PhysicalRenewal.Mehl
