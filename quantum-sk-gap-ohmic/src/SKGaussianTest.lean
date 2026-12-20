module
public import SKReplicaTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}

def gCovTest (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (u : ℝ) (i : ι)
    (f : P → ℝ) (g : ι → ℝ) :=
  gAvg μ b F (fun _ => u) 0 (fun x => F i x * f x) g -
    gAvg μ b F (fun _ => u) 0 f g * gAvg μ b F (fun _ => u) 0 (F i) g

theorem test_tame (h : Tame b) (l : ∀ i, Tame (F i)) (u : ℝ) (i : ι) (w : Tame f) :
    Tame (gCovTest μ b F u i f) :=
  tame_sub (g_avg_tame h l _ _ (tame_mul (l i) w))
    (tame_mul (g_avg_tame h l _ _ w) (g_avg_tame h l _ _ (l i)))

theorem test_product (h : Tame b) (l : ∀ i, Tame (F i)) (u : ℝ) (i : ι) (w : Tame f) :
    Integrable (fun g => g i * gAvg μ b F (fun _ => u) 0 f g) (white ι) := by
  obtain ⟨v,C,r⟩ := g_avg_tame (μ:=μ) h l (fun _ => u) 0 w
  refine ((white_int i).abs.mul_const C).mono'
    (((measurable_pi_apply i).mul v).aestronglyMeasurable) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (r g) (abs_nonneg _)

theorem gaussian_test_parts (h : Tame b) (l : ∀ i, Tame (F i)) (u : ℝ) (i : ι) (w : Tame f) :
    (∫ g, g i * gAvg μ b F (fun _ => u) 0 f g ∂white ι) =
      u * ∫ g, gCovTest μ b F u i f g ∂white ι := by
  rw [← integral_const_mul]
  refine white_parts i ?_ (tame_int (g_avg_tame h l _ _ w))
    ((tame_int (test_tame h l u i w)).const_mul _) (test_product h l u i w)
  intro g t
  let a := fun _ : ι => u
  have c := g_score_cap h l (A:=fun _ => a) (C:=fun _ => 0) (G:=fun t => reseed i (g,t))
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun j => by by_cases e : j = i <;> simp [reseed,e] <;> fun_prop)
  have z := avg_diff (μ:=μ) c (fixed_window (tame_mul (tame_const u) (l i)))
    (reseed_score b F a 0 g i) t w
  simp only [mul_assoc u,expo_cmul] at z
  exact z.congr_deriv (by unfold gCovTest gAvg a;ring)

-- REPORTS
end SK
end
end
#check SK.test_tame
#print axioms SK.test_tame
#check SK.test_product
#print axioms SK.test_product
#check SK.gaussian_test_parts
#print axioms SK.gaussian_test_parts
