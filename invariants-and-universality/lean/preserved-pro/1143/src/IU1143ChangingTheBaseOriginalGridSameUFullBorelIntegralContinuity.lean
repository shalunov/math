module

public import IU1143ChangingTheBaseOriginalRadonGridActualEventLpAndDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

variable {V W ι : Type*} [MeasurableSpace V] [MeasurableSpace W]

/-- Restricted integration on the actual real L¹ quotient. No new density
or conditional expectation is involved. -/
private noncomputable def originalMarkedIntegralCLM1143
    (m : Measure V) (C : Set V) : Lp ℝ 1 m →L[ℝ] ℝ := by
  let M : Lp ℝ 1 m →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∫ z in C, x z ∂m
      map_add' := fun x y =>
        (integral_congr_ae ((Lp.coeFn_add x y).restrict :
          ⇑(x + y) =ᵐ[m.restrict C] ⇑x + ⇑y)).trans
          (integral_add (memLp_one_iff_integrable.mp (Lp.memLp x)).restrict
            (memLp_one_iff_integrable.mp (Lp.memLp y)).restrict)
      map_smul' := fun a x =>
        (integral_congr_ae ((Lp.coeFn_smul a x).restrict :
          ⇑(a • x) =ᵐ[m.restrict C] a • ⇑x)).trans
          (integral_smul a (⇑x)) }
  refine M.mkContinuous 1 ?_
  intro x
  change ‖∫ z in C, x z ∂m‖ ≤ 1 * ‖x‖
  have hx : Integrable (⇑x) m := memLp_one_iff_integrable.mp (Lp.memLp x)
  have hn : (∫ z, ‖x z‖ ∂m) = ‖x‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable x)]
    exact integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable x)
  calc
    ‖∫ z in C, x z ∂m‖ ≤ ∫ z in C, ‖x z‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖x z‖ ∂m :=
      setIntegral_le_integral hx.norm (Filter.Eventually.of_forall (fun z => norm_nonneg (x z)))
    _ = 1 * ‖x‖ := hn.trans (one_mul _).symm

/-- Match arbitrary Borel marked integrals for the actual same U using
precisely equality of cut masses on original grid generators. -/
theorem original_markedIntegral_preserving_originalDenseGrid1143
    (μ : Measure V) [IsFiniteMeasure μ] (ν : Measure W) [IsFiniteMeasure ν]
    (S : ι → Set V) (T : ι → Set W) (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i))
    {A : Set V} {B : Set W} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (U : Lp ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 ν)
    (hDense : DenseRange (Finsupp.linearCombination ℝ (fun i => originalRadonEventLp1143 μ (hS i))))
    (hU : ∀ i, U (originalRadonEventLp1143 μ (hS i)) = originalRadonEventLp1143 ν (hT i))
    (hCell : ∀ i, μ (S i ∩ A) = ν (T i ∩ B)) (x : Lp ℝ 1 μ) :
    (∫ w in B, U x w ∂ν) = ∫ z in A, x z ∂μ := by
  let u : ι → Lp ℝ 1 μ := fun i => originalRadonEventLp1143 μ (hS i)
  let L := (originalMarkedIntegralCLM1143 ν B).comp U.toContinuousLinearMap
  let R := originalMarkedIntegralCLM1143 μ A
  have hSingle (i : ι) : L (u i) = R (u i) := by
    change (∫ w in B, U (originalRadonEventLp1143 μ (hS i)) w ∂ν) =
      ∫ z in A, originalRadonEventLp1143 μ (hS i) z ∂μ
    rw [hU i]
    unfold originalRadonEventLp1143
    rw [setIntegral_indicatorConstLp hB (hT i), setIntegral_indicatorConstLp hA (hS i)]
    exact congrArg (fun d : ℝ≥0∞ => d.toReal • (1 : ℝ)) (hCell i).symm
  have hClosed : IsClosed { y : Lp ℝ 1 μ | L y = R y } := isClosed_eq L.continuous R.continuous
  have hEq : L x = R x := by
    refine hDense.induction_on x hClosed ?_
    intro a
    change L.toLinearMap (Finsupp.linearCombination ℝ u a) =
      R.toLinearMap (Finsupp.linearCombination ℝ u a)
    rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
    have h : (L.toLinearMap ∘ u) = (R.toLinearMap ∘ u) := funext hSingle
    rw [h]
  exact hEq

#print axioms original_markedIntegral_preserving_originalDenseGrid1143

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
