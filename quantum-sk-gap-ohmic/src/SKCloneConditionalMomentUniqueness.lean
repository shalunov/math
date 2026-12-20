module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace V] [mV : MeasurableSpace V]
  [BorelSpace V] [HasOuterApproxClosed V]

private def cloneMeanWeight (B : Ω→ℝ) (x : Ω) : ℝ≥0∞ := ENNReal.ofReal (B x+1)

private theorem cloneMeanWeight_finite (μ : Measure Ω) [IsFiniteMeasure μ] (B : Ω→ℝ)
    (hB : ∀ x,|B x|≤1) : IsFiniteMeasure (μ.withDensity (cloneMeanWeight B)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun _=>(2:ℝ≥0∞)) fun x=>?_ ) ?_
  · have hi : ENNReal.ofReal (B x+1)≤ENNReal.ofReal 2 :=
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hB x)).2])
    simpa [cloneMeanWeight] using hi
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _)

private theorem clone_weighted_moment_integral (μ : Measure Ω) {X : Ω→V} (hX : Measurable X)
    {B : Ω→ℝ} (hB : Measurable B) (hb : ∀ x,|B x|≤1) (F : V →ᵇ ℝ) :
    (∫ v,F v ∂(μ.withDensity (cloneMeanWeight B)).map X)=∫ x,(B x+1)*F (X x) ∂μ := by
  rw [integral_map hX.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  unfold cloneMeanWeight
  rw [integral_withDensity_eq_integral_toReal_smul ((hB.add_const 1).ennreal_ofReal)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change (ENNReal.ofReal (B x+1)).toReal • F (X x) = _
    rw [ENNReal.toReal_ofReal (by linarith [(abs_le.mp (hb x)).1]),smul_eq_mul]

private theorem clone_weighted_moment_set (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω→V} (hX : Measurable X) {B : Ω→ℝ} (hB : Measurable B)
    (hb : ∀ x,|B x|≤1) {S : Set V} (hS : MeasurableSet S) :
    ((μ.withDensity (cloneMeanWeight B)).map X).real S=
      ∫ x in X⁻¹' S, B x+1 ∂μ := by
  unfold Measure.real
  rw [Measure.map_apply hX hS,withDensity_apply _ (hS.preimage hX)]
  have hfi : Integrable (fun x=>B x+1) (μ.restrict (X⁻¹' S)) :=
    (integrable_const (2:ℝ)).mono' (hB.add_const 1).aestronglyMeasurable
      (Eventually.of_forall fun x=>by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(abs_le.mp (hb x)).1],by linarith [(abs_le.mp (hb x)).2]⟩)
  have h0 (x : Ω) : 0≤B x+1 := by linarith only [(abs_le.mp (hb x)).1]
  unfold cloneMeanWeight
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

/-- The exact conditional equality required by the R102
    reconstruction follows from equality against all bounded
    continuous tests of the observed array. Continuity-density
    applies only to finite weighted measures pushed along the true
    array map; the restored-site moments themselves need not be
    continuous functions, and no conditional law is presumed. -/
theorem clone_conditional_mean_from_continuous_test
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω→V} (hX : Measurable X)
    {B C : Ω→ℝ} (hB : Measurable B) (hC : Measurable C)
    (hb : ∀ x,|B x|≤1) (hc : ∀ x,|C x|≤1)
    (h : ∀ F : V →ᵇ ℝ,(∫ x,F (X x)*B x ∂μ)=∫ x,F (X x)*C x ∂μ) :
    μ[B | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      μ[C | MeasurableSpace.comap X inferInstance] := by
  have hBi : Integrable B μ := (integrable_const (1:ℝ)).mono' hB.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact hb x)
  have hCi : Integrable C μ := (integrable_const (1:ℝ)).mono' hC.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact hc x)
  have hm : mV.comap X≤mΩ := hX.comap_le
  have := cloneMeanWeight_finite μ B hb
  have := cloneMeanWeight_finite μ C hc
  have heq : (μ.withDensity (cloneMeanWeight B)).map X = (μ.withDensity (cloneMeanWeight C)).map X := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [clone_weighted_moment_integral μ hX hB hb,clone_weighted_moment_integral μ hX hC hc]
    have hf : Integrable (fun p=>F (X p)) μ := (integrable_const ‖F‖).mono'
      (F.continuous.measurable.comp hX).aestronglyMeasurable
      (Eventually.of_forall fun x=>BoundedContinuousFunction.norm_coe_le_norm F (X x))
    have hbF : Integrable (fun x=>B x*F (X x)) μ :=
      (integrable_const ‖F‖).mono' (hB.mul (F.continuous.measurable.comp hX)).aestronglyMeasurable
        (Eventually.of_forall fun x=>by
          rw [norm_mul,Real.norm_eq_abs (B x)]
          exact (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans
            (by simpa only [one_mul] using BoundedContinuousFunction.norm_coe_le_norm F (X x)))
    have hcF : Integrable (fun x=>C x*F (X x)) μ :=
      (integrable_const ‖F‖).mono' (hC.mul (F.continuous.measurable.comp hX)).aestronglyMeasurable
        (Eventually.of_forall fun x=>by
          rw [norm_mul,Real.norm_eq_abs (C x)]
          exact (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)).trans
            (by simpa only [one_mul] using BoundedContinuousFunction.norm_coe_le_norm F (X x)))
    simp only [add_mul,one_mul]
    rw [integral_add hbF hf,integral_add hcF hf]
    exact congrArg (fun z=>z+∫ x,F (X x) ∂μ)
      (by simpa only [mul_comm] using h F)
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hBi
    (fun s _ _=>integrable_condExp.integrableOn) _ stronglyMeasurable_condExp.aestronglyMeasurable
  intro S hS _
  obtain ⟨T,hT,rfl⟩ := hS
  have hpre : MeasurableSet[mV.comap X] (X⁻¹' T) := ⟨T,hT,rfl⟩
  rw [setIntegral_condExp hm hCi hpre]
  have ht := congrArg (fun ν : Measure V=>ν.real T) heq
  rw [clone_weighted_moment_set μ hX hB hb hT,clone_weighted_moment_set μ hX hC hc hT,
    integral_add hBi.integrableOn (integrable_const _),
    integral_add hCi.integrableOn (integrable_const _)] at ht
  exact (add_right_cancel ht).symm

end SK
end
end
#print axioms SK.clone_conditional_mean_from_continuous_test
