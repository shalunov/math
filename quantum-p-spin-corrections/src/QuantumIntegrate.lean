module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Function
namespace FiniteOrderHelper.QuantumLocal

/-- The Fubini step of FiniteOrder equation (7), in a form that accepts the
actual jointly measurable indicator B and an individual loop's arc bound. -/
theorem integrated_mismatch {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {ν μ : Measure Ω} {τ : Measure T}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (hAC : ν ≪ μ) {B : Ω × T → ℝ} (hB : Measurable B)
    (hBn : ∀ z, 0 ≤ B z) (hB1 : ∀ z, B z ≤ 1)
    (J : Ω → ℝ) (r : ℝ)
    (hArc : ∀ᵐ ω ∂μ, (∫ t, B (ω,t) ∂τ) ≤ r*J ω)
    (hJ : Integrable (fun ω => J ω*|(ν.rnDeriv μ ω).toReal-1|) μ) :
    (∫ t, 2*|(∫ ω, B (ω,t) ∂ν)-(∫ ω, B (ω,t) ∂μ)| ∂τ) ≤
       2*r*(∫ ω, J ω*|(ν.rnDeriv μ ω).toReal-1| ∂μ) := by
  let w : Ω → ℝ := fun ω => (ν.rnDeriv μ ω).toReal
  have hw : Integrable w μ := Measure.integrable_toReal_rnDeriv
  have hw' : Integrable (fun ω => |w ω-1|) μ := (hw.sub (integrable_const 1)).abs
  have hPair : Integrable (fun z : Ω × T => |w z.1-1| *B z) (μ.prod τ) :=
    (hw'.comp_fst τ).mono'
      ((((hw'.comp_fst τ).aestronglyMeasurable).mul
         hB.aestronglyMeasurable))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hBn z))]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB1 z) (abs_nonneg (w z.1-1)))
  have hSingle (t : T) : Integrable (fun ω => |w ω-1| *B (ω,t)) μ :=
    hw'.mono'
      (hw'.aestronglyMeasurable.mul
        (hB.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hBn (ω,t)))]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB1 (ω,t)) (abs_nonneg (w ω-1)))
  have hBase (t : T) : Integrable (fun ω => B (ω,t)) μ :=
    (integrable_const (1:ℝ)).mono' (hB.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hBn (ω,t))] using hB1 (ω,t))
  have hSigned (t : T) : Integrable (fun ω => (w ω-1)*B (ω,t)) μ :=
    (hSingle t).mono'
      ((hw.sub (integrable_const 1)).aestronglyMeasurable.mul
        (hB.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hBn (ω,t))])
  have hPoint (t : T) :
      |(∫ ω, B (ω,t) ∂ν)-(∫ ω, B (ω,t) ∂μ)| ≤ (∫ ω, |w ω-1| *B (ω,t) ∂μ) := by
    have hSeparate :
        (∫ ω, (w ω-1)*B (ω,t) ∂μ) = (∫ ω, B (ω,t) ∂ν)-(∫ ω, B (ω,t) ∂μ) := by
      have hInt : Integrable (fun ω => w ω*B (ω,t)) μ :=
        ((hSigned t).add (hBase t)).congr (ae_of_all _ (fun ω => by dsimp; ring))
      simp_rw [sub_mul,one_mul]
      rw [integral_sub hInt (hBase t), integral_toReal_rnDeriv_mul hAC]
    rw [←hSeparate]
    simpa only [abs_mul,abs_of_nonneg (hBn _)] using
       (abs_integral_le_integral_abs (f := fun ω => (w ω-1)*B (ω,t)) (μ := μ))
  have hMeas (m : Measure Ω) [IsFiniteMeasure m] :
      Measurable (fun t => ∫ ω, B (ω,t) ∂m) :=
    hB.stronglyMeasurable.integral_prod_left'.measurable
  have hTime : Integrable (fun t => |(∫ ω, B (ω,t) ∂ν)-(∫ ω, B (ω,t) ∂μ)|) τ :=
    hPair.integral_prod_right.mono' ((continuous_abs.measurable.comp ((hMeas ν).sub (hMeas μ))).aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,abs_abs]
        exact hPoint t)
  have hI := integral_mono hTime hPair.integral_prod_right hPoint
  rw [← integral_integral_swap (f := fun (ω : Ω) (t : T) => |w ω-1| *B (ω,t)) hPair] at hI
  rw [integral_const_mul]
  calc
    _ ≤ 2*(∫ ω, ∫ t, |w ω-1| *B (ω,t) ∂τ ∂μ) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ _ := by
      have hF (ω : Ω) : (∫ t, |w ω-1| *B (ω,t) ∂τ) =
          |w ω-1| *(∫ t, B (ω,t) ∂τ) := integral_const_mul _ _
      simp_rw [hF]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← integral_const_mul]
      refine integral_mono_ae ?_ (hJ.const_mul r) ?_
      · simpa only [integral_const_mul] using hPair.integral_prod_left
      · filter_upwards [hArc] with ω hω
        dsimp [w]
        convert mul_le_mul_of_nonneg_left hω (abs_nonneg (w ω-1)) using 1 <;> ring

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.integrated_mismatch
