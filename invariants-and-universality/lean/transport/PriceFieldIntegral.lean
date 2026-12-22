/-
The finite-section argument follows Mathlib's
ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite and
Measurable.lintegral_kernel_prod_right (Rémy Degenne, 2023; Apache-2.0,
Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679).
We use raw finite measures with measurable evaluation instead of a kernel
instance, and no new import of the kernel integration stack.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

public section
open scoped ENNReal Topology
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- Sections of a jointly measurable event have measurably varying masses. -/
theorem measurable_varying_section (μ : T → Measure X)
    (hμf : ∀ t, IsFiniteMeasure (μ t))
    (hμ : ∀ U : Set X, MeasurableSet U → Measurable (fun t => μ t U))
    {S : Set (T × X)} (hS : MeasurableSet S) :
    Measurable fun t => μ t (Prod.mk t ⁻¹' S) := by
  classical
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp only [preimage_empty, measure_empty, measurable_const]
  | basic S hS =>
    simp only [Set.mem_image2, Set.mem_ofPred_eq] at hS
    obtain ⟨U, hU, V, hV, rfl⟩ := hS
    have hEq : (fun t => μ t (Prod.mk t ⁻¹' (U ×ˢ V))) =
        (fun t => if t ∈ U then μ t V else 0) := by
      ext t
      rw [mk_preimage_prod_right_eq_if]
      split_ifs
      · rfl
      · exact measure_empty
    rw [hEq]
    exact Measurable.ite hU (hμ V hV) measurable_const
  | compl S hS IH =>
    have hEq (t : T) : μ t (Prod.mk t ⁻¹' Sᶜ) =
        μ t univ - μ t (Prod.mk t ⁻¹' S) := by
      have := hμf t
      rw [preimage_compl, measure_compl (measurable_prodMk_left hS) (measure_ne_top _ _)]
    simp_rw [hEq]
    exact (hμ univ MeasurableSet.univ).sub IH
  | iUnion U hdisj hU IH =>
    have hEq (t : T) : μ t (Prod.mk t ⁻¹' ⋃ n, U n) =
        ∑' n, μ t (Prod.mk t ⁻¹' U n) := by
      rw [preimage_iUnion, measure_iUnion]
      · exact hdisj.mono fun _ _ => .preimage _
      · exact fun n => measurable_prodMk_left (hU n)
    simpa only [hEq] using Measurable.tsum IH

/-- Integrating a jointly measurable nonnegative function against finite
measures with measurable evaluations yields a measurable parameter function. -/
theorem measurable_varying_lintegral (μ : T → Measure X)
    (hμf : ∀ t, IsFiniteMeasure (μ t))
    (hμ : ∀ U : Set X, MeasurableSet U → Measurable (fun t => μ t U))
    {f : T × X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun t => ∫⁻ x, f (t, x) ∂μ t := by
  classical
  let F : ℕ → SimpleFunc (T × X) ℝ≥0∞ := SimpleFunc.eapprox f
  have h (t : T) (x : X) : (⨆ n, F n (t,x)) = f (t,x) := SimpleFunc.iSup_eapprox_apply hf _
  simp_rw [← h]
  have hEq (t : T) : (∫⁻ x, ⨆ n, F n (t, x) ∂μ t) = ⨆ n, ∫⁻ x, F n (t,x) ∂μ t := by
    rw [lintegral_iSup]
    · exact fun n => (F n).measurable.comp measurable_prodMk_left
    · exact fun i j hij x => SimpleFunc.monotone_eapprox f hij _
  simp_rw [hEq]
  refine .iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun g => Measurable (fun t : T => ∫⁻ x : X, g (t,x) ∂μ t)) ?_ ?_ (F n)
  · intro c S hS
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    have hInd (t : T) : (∫⁻ x, S.indicator (fun _ => c) (t,x) ∂μ t) =
        c * μ t (Prod.mk t ⁻¹' S) := lintegral_indicator_const_comp measurable_prodMk_left hS c
    change Measurable (fun t => ∫⁻ x, S.indicator (fun _ => c) (t,x) ∂μ t)
    simp_rw [hInd]
    exact (measurable_varying_section μ hμf hμ hS).const_mul c
  · intro g₁ g₂ _ hg₁ hg₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have hAdd (t : T) : (∫⁻ x, g₁ (t,x) + g₂ (t,x) ∂μ t) =
        (∫⁻ x, g₁ (t,x) ∂μ t) + ∫⁻ x, g₂ (t,x) ∂μ t :=
      lintegral_add_left (g₁.measurable.comp measurable_prodMk_left) _
    simp_rw [hAdd]
    exact hg₁.add hg₂

/-- Nonnegative real integrals are measurable for raw finite marginal fields
whose real evaluation maps are measurable. -/
theorem measurable_varying_integral_nonneg (μ : T → Measure X)
    (hμf : ∀ t, IsFiniteMeasure (μ t))
    (hμ : ∀ U : Set X, MeasurableSet U → Measurable (fun t => (μ t).real U))
    {f : T × X → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) :
    Measurable fun t => ∫ x, f (t, x) ∂μ t := by
  have hEval (U : Set X) (hU : MeasurableSet U) : Measurable (fun t => μ t U) := by
    have hEq (t : T) : ENNReal.ofReal ((μ t).real U) = μ t U := by
      have := hμf t
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hM : Measurable (fun t => ENNReal.ofReal ((μ t).real U)) :=
      ENNReal.measurable_ofReal.comp (hμ U hU)
    simp_rw [hEq] at hM
    exact hM
  have hEq (t : T) : (∫ x, f (t,x) ∂μ t) =
      (∫⁻ x, ENNReal.ofReal (f (t,x)) ∂μ t).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hf0 (t,x))
      (hf.comp measurable_prodMk_left).aestronglyMeasurable
  simp_rw [hEq]
  exact (measurable_varying_lintegral μ hμf hEval (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal

end InvariantsUniversality.Transport.FiniteObservable

