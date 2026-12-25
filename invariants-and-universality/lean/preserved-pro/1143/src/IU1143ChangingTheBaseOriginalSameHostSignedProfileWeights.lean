module

public import IU1143ChangingTheBaseOriginalSameHostMarkedFiniteProfile
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal BigOperators MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

section SignedFiniteProfile

variable {ι : Type*} [Fintype ι] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def weightedProfile (a : ι → ℝ) (w : ι → Bool) : ℝ :=
  ∑ i, if w i = true then a i else 0

theorem weightedProfile_comp_eq {Ω : Type*} (A : ι → Set Ω) (a : ι → ℝ) :
    weightedProfile a ∘ finiteClopenProfile A =
      fun x => ∑ i, (A i).indicator (fun _ => a i) x := by
  classical
  funext x
  simp only [comp_apply,weightedProfile]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x ∈ A i <;> simp [finiteClopenProfile,hi]

/-- The actual signed coefficient read in the original grid has equal
nonnegative norm integrals, using the already certified physical profile law
as an equality of pushforwards; there is no independence or new measure. -/
theorem finiteGrid_lintegral_enorm_eq_of_profileLaw
    (μ : Measure X) (ν : Measure Y) (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hLaw : μ.map (finiteClopenProfile A) = ν.map (finiteClopenProfile B))
    (a : ι → ℝ) :
    (∫⁻ x, ‖∑ i, (A i).indicator (fun _ => a i) x‖ₑ ∂μ) =
      ∫⁻ y, ‖∑ i, (B i).indicator (fun _ => a i) y‖ₑ ∂ν := by
  let f : (ι → Bool) → ℝ≥0∞ := fun w => ‖weightedProfile a w‖ₑ
  have hf : Measurable f := measurable_of_finite f
  calc
    (∫⁻ x, ‖∑ i, (A i).indicator (fun _ => a i) x‖ₑ ∂μ) =
        ∫⁻ w, f w ∂(μ.map (finiteClopenProfile A)) := by
      rw [lintegral_map hf (finiteClopenProfile_measurable A hA)]
      exact (congrArg (fun g : X → ℝ => ∫⁻ x, ‖g x‖ₑ ∂μ) (weightedProfile_comp_eq A a)).symm
    _ = ∫⁻ w, f w ∂(ν.map (finiteClopenProfile B)) :=
      congrArg (fun ξ : Measure (ι → Bool) => ∫⁻ w, f w ∂ξ) hLaw
    _ = ∫⁻ y, ‖∑ i, (B i).indicator (fun _ => a i) y‖ₑ ∂ν := by
      rw [lintegral_map hf (finiteClopenProfile_measurable B hB)]
      exact congrArg (fun g : Y → ℝ => ∫⁻ y, ‖g y‖ₑ ∂ν) (weightedProfile_comp_eq B a)

end SignedFiniteProfile

section ActualFiniteCoefficientSupport

variable {I Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Coercions of the actual event indicators supply precisely this input.
Discard no finite support terms or cancellations when taking representatives. -/
theorem coefficientReadout_ae_of_eventRepresentatives (μ : Measure Ω)
    (A : I → Set Ω) (g : I → Ω → ℝ)
    (hg : ∀ i, g i =ᵐ[μ] (A i).indicator (fun _ => (1 : ℝ)))
    (a : I →₀ ℝ) :
    Finsupp.linearCombination ℝ g a =ᵐ[μ]
      (fun x => ∑ i : ↥a.support, (A i).indicator (fun _ => a i) x) := by
  classical
  have ht : ∀ᵐ x ∂μ, ∀ i : ↥a.support,
      g i x = (A i).indicator (fun _ => (1 : ℝ)) x :=
    ae_all_iff.mpr fun i => hg i
  filter_upwards [ht] with x hx
  rw [Finsupp.linearCombination_apply]
  change (∑ i ∈ a.support, a i • g i) x =
    ∑ i : ↥a.support, (A i).indicator (fun _ => a i) x
  rw [Finset.sum_apply, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, hx i]
  by_cases hi : x ∈ A i
  · simp only [Set.indicator_of_mem hi, smul_eq_mul, mul_one]
  · simp only [Set.indicator_of_notMem hi, smul_eq_mul, mul_zero]

end ActualFiniteCoefficientSupport

#print axioms finiteGrid_lintegral_enorm_eq_of_profileLaw
#print axioms coefficientReadout_ae_of_eventRepresentatives

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
