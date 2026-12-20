module
public import SKRowMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

theorem exp_swap {f : (ι → ℝ) → P → ℝ} {b : P → ℝ}
    (m : Measurable (Function.uncurry f)) (t : Tame b)
    (l : ∀ p, (∫ g, Real.exp (f g p) ∂white ι) = Real.exp (b p)) :
    Integrable (fun g => expoZ μ (f g)) (white ι) ∧
    (∫ g, expoZ μ (f g) ∂white ι) = expoZ μ b := by
  have j : Integrable (Function.uncurry (fun g p => Real.exp (f g p))) ((white ι).prod μ) := by
    apply (integrable_prod_iff' m.exp.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with p
      by_contra h
      exact (Real.exp_pos _).ne' ((l p).symm.trans (integral_undef h))
    · refine (tame_int (tame_exp t)).congr ?_
      filter_upwards with p
      simp only [Function.uncurry,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),l]
  refine ⟨j.integral_prod_left,?_⟩
  unfold expoZ
  rw [integral_integral_swap j]
  simp_rw [l]

theorem dot_tame (k : ∀ i, Tame (F i)) : Tame (Function.uncurry (rowDot F)) :=
  tame_sum (F:=fun i (z : P × P) => F i z.1 * F i z.2) fun i =>
    tame_mul (pair_tame (k i) measurable_fst) (pair_tame (k i) measurable_snd)

theorem row_mass_mean (k : ∀ i, Tame (F i)) :
    Integrable (rowMass μ F) (white ι) ∧ (∫ g, rowMass μ F g ∂white ι) = 1 := by
  have a := exp_swap (μ:=μ) (noise_meas k) (tame_const 0) (fun p => by
    rw [noise_average,Real.exp_zero])
  exact ⟨a.1,a.2.trans (by simp [expoZ])⟩

theorem row_mass_second (k : ∀ i, Tame (F i)) :
    Integrable (fun g => rowMass μ F g ^ 2) (white ι) ∧
    (∫ g, rowMass μ F g ^ 2 ∂white ι) = expoZ (μ.prod μ) (Function.uncurry (rowDot F)) := by
  let f := fun g (z : P × P) => rowNoise F g z.1 + rowNoise F g z.2
  have r := noise_meas k
  have m : Measurable (Function.uncurry f) :=
    (r.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      (r.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have e (g : ι → ℝ) : rowMass μ F g ^ 2 = expoZ (μ.prod μ) (f g) := by
    simp only [rowMass,expoZ,f,Real.exp_add,sq]
    exact (integral_prod_mul (fun p => Real.exp (rowNoise F g p))
      (fun p => Real.exp (rowNoise F g p))).symm
  simp_rw [e]
  exact exp_swap m (dot_tame k) (fun z => noise_pair F z.1 z.2)

-- REPORTS
end SK
end
end
#check SK.exp_swap
#print axioms SK.exp_swap
#check SK.dot_tame
#print axioms SK.dot_tame
#check SK.row_mass_mean
#print axioms SK.row_mass_mean
#check SK.row_mass_second
#print axioms SK.row_mass_second
