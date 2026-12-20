module
public import SKMassError

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

theorem directed_log {x y a t : ℝ} (u : 0 < x) (v : 0 < y) (b : y⁻¹ ^ 2 ≤ a) (h : 0 < t) :
    2*t*(Real.log x - Real.log y) ≤ (x-y)^2 + t^2*a := by
  rw [← Real.log_div u.ne' v.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos u v))
    (by positivity : 0 ≤ 2*t)).trans ?_
  rw [show x/y-1 = (x-y)*y⁻¹ by field_simp]
  linarith [sq_nonneg (x-y-t*y⁻¹),mul_le_mul_of_nonneg_left b (sq_nonneg t)]

def empiricalWick (F : ι → P → ℝ) (x : Fin m → P) :=
  wickValue (flat m) (fun _ => 0) (empiricalF F x)

theorem empirical_wick_meas (k : ∀ i, Tame (F i)) (m : ℕ) :
    Measurable (empiricalWick (m:=m) F) :=
  (empirical_meas k m).log.stronglyMeasurable.integral_prod_left'.measurable

theorem log_sample_point [NeZero m] (k : ∀ i, Tame (F i)) (r : ∀ p, rowDot F p p ≤ C)
    (x : Fin m → P) (j : Integrable (fun g => massError μ F g x) (white ι))
    {t : ℝ} (a : 0 < t) :
    2*t*|empiricalWick F x - wickValue μ (fun _ => 0) F| ≤
      (∫ g, massError μ F g x ∂white ι) + t^2*Real.exp (3*C) := by
  have v : ∀ i, Tame (empiricalF F x i) := fun _ => finite_tame _
  have h := row_log_int (μ:=flat m) v
  have w := row_log_int (μ:=μ) k
  have o (g : ι → ℝ) : 0 < rowMass (flat m) (empiricalF F x) g := expo_pos (noise_tame v g)
  have p (g : ι → ℝ) : 0 < rowMass μ F g := expo_pos (noise_tame k g)
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*t),neg_sub]
  apply max_le
  · obtain ⟨y,l⟩ := inverse_mean (μ:=μ) k r
    have g := integral_mono ((h.sub w).const_mul (2*t)) (j.add (y.const_mul (t^2))) (fun g =>
      directed_log (o g) (p g) (inverse_point k g) a)
    simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,integral_sub h w,
      integral_add j (y.const_mul _)] at g
    exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (sq_nonneg t)))
  obtain ⟨y,l⟩ := inverse_mean (μ:=flat m) v (C:=C) (fun i => r (x i))
  have g := integral_mono ((w.sub h).const_mul (2*t)) (j.add (y.const_mul (t^2)))
    (fun g => by
      have f := directed_log (p g) (o g) (inverse_point v g) a
      rw [sub_sq_comm] at f
      exact f)
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,integral_sub w h,
    integral_add j (y.const_mul _)] at g
  exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (sq_nonneg t)))

-- REPORTS
end SK
end
end
#check SK.directed_log
#print axioms SK.directed_log
#check SK.empirical_wick_meas
#print axioms SK.empirical_wick_meas
#check SK.log_sample_point
#print axioms SK.log_sample_point
