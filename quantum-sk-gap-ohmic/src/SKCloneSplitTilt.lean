module
public import SKCloneGroupNormalizedEvent
public import SKCloneVectorHeat
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- After the split, the exact normalized zero-test child law
    factors independently under the sum of one-clone payoffs.
    This is a law identity, not just additivity of the untested
    numerical log partition. -/
theorem clone_split_normalized_tilt (f : I→Ω→ℝ) (hfm : ∀ i,Measurable (f i))
    (hf : ∀ i,Integrable (fun x=>Real.exp (f i x)) μ) :
    (Measure.pi (fun _ : I=>μ)).tilted (fun x=>∑ i,f i (x i)) =
      Measure.pi (fun i=>μ.tilted (f i)) := by
  let Z := fun i=>∫ x,Real.exp (f i x) ∂μ
  have hZ := clone_independent_group_partition μ 1 f
  simp only [one_mul] at hZ
  let w := fun i x=>ENNReal.ofReal (Real.exp (f i x)/Z i)
  have hm i : Measurable (w i) := ((hfm i).exp.div_const _).ennreal_ofReal
  have hP i : IsProbabilityMeasure (μ.withDensity (w i)) := isProbabilityMeasure_tilted (hf i)
  have he := clone_pi_normalized_density (μ:=μ) w hm hP
  rw [show (fun i=>μ.tilted (f i)) = (fun i=>μ.withDensity (w i)) from rfl,he]
  unfold Measure.tilted
  congr 1
  funext x
  rw [hZ,Real.exp_sum]
  unfold w
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _=>(Real.exp_pos _).le)),Finset.prod_div_distrib]

set_option linter.unusedSectionVars false in
/-- Before the split, the same common child is tilted by exactly
    A times the one-clone value, not A times the group value.
    This identity retains the normalization even at A=0. -/
theorem clone_common_normalized_tilt {d : ℝ} (hd : d≠0) (a : ℝ) (f : Ω→ℝ) :
    μ.tilted (fun x=>a/d*(d*f x))=μ.tilted (fun x=>a*f x) := by
  congr 1
  funext x
  field_simp

end SK
end
end
#print axioms SK.clone_split_normalized_tilt
#print axioms SK.clone_common_normalized_tilt
