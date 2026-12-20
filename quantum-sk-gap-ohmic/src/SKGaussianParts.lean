module
public import SKGaussianTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}

omit [MeasurableSpace P] in
theorem reseed_score (b : P → ℝ) (F : ι → P → ℝ) (a c g : ι → ℝ) (i : ι) (t : ℝ) (p : P) :
    HasDerivAt (fun u => gScore b F a c (reseed i (g,u)) p) (a i * F i p) t := by
  have h (j : ι) : HasDerivAt (fun u => (a j * reseed i (g,u) j) * F j p +
      c j * (F j p * F j p)) (if j = i then a j * F j p else 0) t := by
    by_cases e : j = i
    · simpa [reseed,e] using ((((hasDerivAt_id' t).const_mul (a i)).mul_const (F i p)).add_const
        (c i * (F i p * F i p)))
    · simp only [reseed,if_neg e];exact hasDerivAt_const _ _
  simpa only [gScore,sum_ite_eq',Finset.mem_univ,if_true] using
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => h j)).const_add (b p)

def gVar (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (a c : ι → ℝ)
    (i : ι) (g : ι → ℝ) := gAvg μ b F a c (fun p => F i p * F i p) g -
      gAvg μ b F a c (F i) g * gAvg μ b F a c (F i) g

theorem reseed_avg (h : Tame b) (k : ∀ i, Tame (F i)) (a c g : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun u => gAvg μ b F a c (F i) (reseed i (g,u)))
      (a i * gVar μ b F a c i (reseed i (g,t))) t := by
  have ca := g_score_cap h k (A:=fun _ => a) (C:=fun _ => c) (G:=fun t => reseed i (g,t))
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun j => by by_cases e : j = i <;> simp [reseed,e] <;> fun_prop)
  have z := avg_diff (μ:=μ) ca (fixed_window (tame_mul (tame_const (a i)) (k i)))
    (reseed_score b F a c g i) t (k i)
  simp only [mul_assoc (a i),expo_cmul] at z
  unfold gVar gAvg
  convert z using 1
  ring

theorem g_var_tame (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) (i : ι) :
    Tame (gVar μ b F a c i) := by
  have l := g_avg_tame (μ:=μ) h k a c (k i)
  unfold gVar
  simpa only [sub_eq_add_neg,neg_one_mul] using
    tame_add (g_avg_tame (μ:=μ) h k a c (tame_mul (k i) (k i)))
      (tame_mul (tame_const (-1)) (tame_mul l l))

theorem g_product_int (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) (i : ι) :
    Integrable (fun g => g i * gAvg μ b F a c (F i) g) (white ι) := by
  obtain ⟨l,C,r⟩ := g_avg_tame (μ:=μ) h k a c (k i)
  refine ((white_int i).abs.mul_const C).mono'
    (((measurable_pi_apply i).mul l).aestronglyMeasurable) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (r g) (abs_nonneg _)

theorem gaussian_variance (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) (i : ι) :
    (∫ g, g i * gAvg μ b F a c (F i) g ∂white ι) =
      ∫ g, a i * gVar μ b F a c i g ∂white ι :=
  white_parts i (fun g => reseed_avg h k a c g i) (tame_int (g_avg_tame h k a c (k i)))
    ((tame_int (g_var_tame h k a c i)).const_mul _) (g_product_int h k a c i)

-- REPORTS
end SK
end
end
#check SK.reseed_score
#print axioms SK.reseed_score
#check SK.reseed_avg
#print axioms SK.reseed_avg
#check SK.g_var_tame
#print axioms SK.g_var_tame
#check SK.g_product_int
#print axioms SK.g_product_int
#check SK.gaussian_variance
#print axioms SK.gaussian_variance
