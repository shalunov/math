module
public import SKClockDeficit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {f g : P → ℝ} {F : P × T → ℝ}

theorem tame_sub (a : Tame f) (b : Tame g) : Tame (fun p => f p - g p) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using tame_add a (tame_mul (tame_const (-1)) b)

theorem tame_sq (a : Tame f) : Tame (fun p => f p ^ 2) := by
  simpa only [sq] using tame_mul a a

theorem tame_row (a : Tame F) (p : P) : Tame (fun t => F (p,t)) :=
  pair_tame (r:=fun t => (p,t)) a (measurable_const.prodMk measurable_id)

theorem tame_col (a : Tame F) (t : T) : Tame (fun p => F (p,t)) :=
  pair_tame (r:=fun p => (p,t)) a (measurable_id.prodMk measurable_const)

theorem tame_avg (a : Tame F) (ν : Measure T) [IsProbabilityMeasure ν] :
    Tame (fun p => ∫ t, F (p,t) ∂ν) := by
  obtain ⟨m,C,b⟩ := a
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,C,fun p => ?_⟩
  exact (abs_integral_le_integral_abs ..).trans
    ((integral_mono (tame_int (tame_row (F:=F) ⟨m,C,b⟩ p)).abs (integrable_const C)
      (fun t => b (p,t))).trans_eq (by simp))

def clockVar (μ : Measure P) (f : P → ℝ) :=
  ∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ

theorem tame_var (a : Tame F) (ν : Measure T) [IsProbabilityMeasure ν] :
    Tame (fun p => clockVar ν (fun t => F (p,t))) :=
  tame_avg (F:=fun z => (F z - ∫ t, F (z.1,t) ∂ν)^2)
    (tame_sq (tame_sub a (pair_tame (r:=@Prod.fst P T) (f:=fun p => ∫ t, F (p,t) ∂ν) (tame_avg a ν) measurable_fst))) ν

theorem var_expand (μ : Measure P) [IsProbabilityMeasure μ] (a : Tame f) :
    clockVar μ f = (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ)^2 := by
  let m := ∫ x, f x ∂μ
  have e (x) : (f x-m)^2 = f x ^ 2 - 2*m*f x + m^2 := by ring
  change (∫ x, (f x-m)^2 ∂μ) = _
  simp_rw [e]
  rw [integral_add (f:=fun x => f x ^ 2 - 2*m*f x) (g:=fun _ => m^2)
    ((tame_int (tame_sq a)).sub ((tame_int a).const_mul (2*m))) (integrable_const _),
    integral_sub (tame_int (tame_sq a)) ((tame_int a).const_mul _),integral_const_mul]
  simp [m]
  ring

theorem var_diff (μ : Measure P) [IsProbabilityMeasure μ] (a : Tame f) :
    clockVar μ f = ∫ z, f z.1*f z.1 - f z.1*f z.2 ∂μ.prod μ := by
  have h := pair_tame (r:=@Prod.fst P P) a measurable_fst
  have k := pair_tame (r:=@Prod.snd P P) a measurable_snd
  rw [var_expand μ a,integral_sub (tame_int (tame_mul h h)) (tame_int (tame_mul h k)),
    integral_prod_mul f f,integral_fun_fst (fun x => f x*f x)]
  simp [sq]

theorem var_div (μ : Measure P) (f : P → ℝ) (z : ℝ) :
    clockVar μ (fun x => f x/z) = clockVar μ f / z^2 := by
  simp only [clockVar,integral_div,← sub_div,div_pow]

theorem sq_integral_le (a : Tame f) (μ : Measure P) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  apply sub_nonneg.mp
  rw [← var_expand μ a]
  exact integral_nonneg fun x => sq_nonneg _

-- REPORTS
end SK
end
end
#check SK.tame_sub
#print axioms SK.tame_sub
#check SK.tame_sq
#print axioms SK.tame_sq
#check SK.tame_row
#print axioms SK.tame_row
#check SK.tame_col
#print axioms SK.tame_col
#check SK.tame_avg
#print axioms SK.tame_avg
#check SK.tame_var
#print axioms SK.tame_var
#check SK.var_expand
#print axioms SK.var_expand
#check SK.var_diff
#print axioms SK.var_diff
#check SK.var_div
#print axioms SK.var_div
#check SK.sq_integral_le
#print axioms SK.sq_integral_le
