module
public import SKClockVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : P → ℝ} {F : P × T → ℝ}

theorem tame_swap (a : Tame F) : Tame (fun z : T × P => F (z.2,z.1)) :=
  pair_tame (r:=@Prod.swap T P) a measurable_swap

theorem var_condition (μ : Measure P) (ν : Measure T) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : Tame F) :
    clockVar (μ.prod ν) F = (∫ p, clockVar ν (fun t => F (p,t)) ∂μ) +
      clockVar μ (fun p => ∫ t, F (p,t) ∂ν) := by
  rw [var_expand _ a,var_expand _ (tame_avg a ν),integral_prod _ (tame_int a),
    integral_prod _ (tame_int (tame_sq a))]
  simp_rw [fun p => var_expand ν (tame_row a p)]
  rw [integral_sub (tame_int (tame_avg (tame_sq a) ν)) (tame_int (tame_sq (tame_avg a ν)))]
  ring

theorem var_mean_le (μ : Measure P) (ν : Measure T) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : Tame F) :
    clockVar μ (fun p => ∫ t, F (p,t) ∂ν) ≤ ∫ t, clockVar μ (fun p => F (p,t)) ∂ν := by
  let m (t) := ∫ p, F (p,t) ∂μ
  have b : Tame m := tame_avg (tame_swap a) μ
  have c := tame_sub a (pair_tame (r:=@Prod.snd P T) b measurable_snd)
  have e := integral_prod_symm (fun z => (F z - m z.2)^2) (tame_int (μ:=μ.prod ν) (tame_sq c))
  change clockVar μ _ ≤ ∫ t, (∫ p, (F (p,t)-m t)^2 ∂μ) ∂ν
  rw [← e,integral_prod _ (tame_int (tame_sq c)),clockVar]
  apply integral_mono (tame_int (tame_sq (tame_sub (tame_avg a ν) (tame_const _))))
    (tame_int (tame_avg (tame_sq c) ν))
  intro p
  have u := sq_integral_le (tame_sub (tame_row a p) b) ν
  rw [integral_sub (tame_int (tame_row a p)) (tame_int b)] at u
  have r : (∫ t, m t ∂ν) = ∫ p, ∫ t, F (p,t) ∂ν ∂μ :=
    (integral_prod_symm F (tame_int a)).symm.trans (integral_prod F (tame_int a))
  rw [r] at u
  exact u

theorem var_tensor (μ : Measure P) (ν : Measure T) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : Tame F) :
    clockVar (μ.prod ν) F ≤ (∫ p, clockVar ν (fun t => F (p,t)) ∂μ) +
      ∫ t, clockVar μ (fun p => F (p,t)) ∂ν := by
  rw [var_condition μ ν a]
  exact add_le_add le_rfl (var_mean_le μ ν a)

-- REPORTS
end SK
end
end
#check SK.tame_swap
#print axioms SK.tame_swap
#check SK.var_condition
#print axioms SK.var_condition
#check SK.var_mean_le
#print axioms SK.var_mean_le
#check SK.var_tensor
#print axioms SK.var_tensor
